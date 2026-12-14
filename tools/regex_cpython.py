"""Read bounded regex inputs from a CPython checkout, without importing its tests.

The two source files supply inputs only. test-regex.py computes results with
the host's re module. In particular we never evaluate the Python expressions
in the expected-result fields of re_tests.py.
"""

import _sre
import ast
from dataclasses import dataclass
from inspect import signature
from pathlib import Path
import re
import string

END = 0x7fffffff
MAX_SIZE = 4096
METHODS = {name: signature(getattr(re.Pattern, name)) for name in
           ("match", "search", "fullmatch", "finditer", "findall", "split", "sub", "subn")}
FUNCTIONS = {name: signature(getattr(re, name)) for name in (*METHODS, "compile", "escape")}


@dataclass(frozen=True)
class Pattern:
    source: str | bytes
    flags: int


def value(node, env):
    """Resolve the constant expressions used in table rows and test loops."""
    try:
        result = literal(node, env)
        if isinstance(result, (str, bytes, tuple, range)) and len(result) > MAX_SIZE:
            return None
    except (KeyError, TypeError, ValueError, OverflowError, IndexError):
        return None
    return result


def literal(node, env):
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.Name):
        return env[node.id]
    if isinstance(node, (ast.Tuple, ast.List)):
        return tuple(value(item, env) for item in node.elts)
    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
        if node.value.id == "re" and node.attr in re.RegexFlag.__members__:
            return int(re.RegexFlag[node.attr])
        if node.value.id == "string" and node.attr in ("digits", "ascii_letters"):
            return getattr(string, node.attr)
        if node.value.id == "self":
            return env[node.attr]
    if isinstance(node, ast.Compare) and len(node.ops) == 1:
        x, y = value(node.left, env), value(node.comparators[0], env)
        if x is not None and y is not None:
            if isinstance(node.ops[0], ast.Lt):
                return x < y
            if isinstance(node.ops[0], ast.In):
                return x in y
    if isinstance(node, ast.BinOp):
        a, b = value(node.left, env), value(node.right, env)
        if a is None or b is None:
            return None
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.BitOr):
            return a | b
        if isinstance(node.op, ast.Mult):
            if isinstance(a, int):
                a, b = b, a
            if isinstance(a, (bytes, str)) and len(a) * b <= MAX_SIZE:
                return a * b
        if isinstance(node.op, ast.Pow) and a == 2 and 0 <= b <= 256:
            return 2**b
        if isinstance(node.op, ast.Mod) and isinstance(a, str):
            if not re.search(r"%(?![0-9]{0,2}[cdosx%])", a):
                return a % b
    if isinstance(node, ast.GeneratorExp) and len(node.generators) == 1:
        loop = node.generators[0]
        items = value(loop.iter, env)
        if isinstance(loop.target, ast.Name) and not loop.ifs and isinstance(items, range):
            return tuple(value(node.elt, {**env, loop.target.id: x}) for x in items)
    if not isinstance(node, ast.Call):
        return None

    name = ast.unparse(node.func)
    args = [value(a, env) for a in node.args]
    if name == "range":
        return range(*args)
    if name == "chr":
        return chr(*args)
    if name in ("S", "B", "my_unicode", "proxy"):
        return args[0]
    if name in ("bytes", "bytearray", "memoryview") and isinstance(args[0], (tuple, range, bytes)):
        return bytes(args[0])
    if name == "map" and ast.unparse(node.args[0]) == "chr":
        return tuple(map(chr, args[1]))
    if name == "re.escape":
        return re.escape(*args)
    if name == "re.compile":
        flags = args[1] if len(args) > 1 else 0
        for kw in node.keywords:
            if kw.arg == "flags":
                flags = value(kw.value, env)
        return Pattern(args[0], flags)
    if isinstance(node.func, ast.Attribute):
        obj = value(node.func.value, env)
        if node.func.attr == "replace" and isinstance(obj, str):
            return obj.replace(*args)
        if node.func.attr == "join" and isinstance(obj, str):
            return obj.join(args[0])
        if node.func.attr == "encode" and isinstance(obj, str) and args in ([], ["ascii"], ["utf-8"]):
            return obj.encode(*args)
        if node.func.attr == "decode" and isinstance(obj, bytes) and not args:
            return obj.decode()


class Inputs(ast.NodeVisitor):
    def __init__(self):
        self.rows = {}
        self.env = {"MAXGROUPS": _sre.MAXGROUPS, "MAXREPEAT": _sre.MAXREPEAT}

    def add(self, operation, pattern, flags=0, **kwargs):
        if not isinstance(pattern, (str, bytes)):
            return
        empty = pattern[:0]
        text = kwargs.get("string", empty)
        repl = kwargs.get("repl", empty)
        pos = kwargs.get("pos", 0)
        endpos = kwargs.get("endpos", END)
        limit = kwargs.get("count", kwargs.get("maxsplit", 0))
        if any(type(x) is not int or x < 0 for x in (flags, pos, endpos, limit)):
            return
        if any(type(v) is not type(pattern) or len(v) > MAX_SIZE for v in (text, repl)):
            return
        if isinstance(pattern, str):
            try:
                (pattern + text + repl).encode()
            except UnicodeEncodeError:
                return  # Lone surrogates have no UTF-8 representation.
        if operation == "sub":
            operation = "subn"
        self.rows[operation, pattern, flags, text, pos, endpos, repl, limit] = None

    def table(self, tree):
        for stmt in tree.body:
            if (isinstance(stmt, ast.Assign) and isinstance(stmt.targets[0], ast.Name)
                    and isinstance(stmt.value, ast.Constant)):
                self.env[stmt.targets[0].id] = value(stmt.value, self.env)
            # Includes both literal lists and later tests.extend([...]) rows.
            for row in ast.walk(stmt):
                if not isinstance(row, ast.Tuple) or len(row.elts) not in (2, 3, 5):
                    continue
                p, s = (value(a, self.env) for a in row.elts[:2])
                if not isinstance(p, str) or not isinstance(s, str):
                    continue
                if len(row.elts) == 2:
                    for op in ("search", "match", "fullmatch"):
                        self.add(op, p, string=s)
                    continue
                outcome = ast.unparse(row.elts[2])
                if outcome == "SYNTAX_ERROR":
                    self.add("compile", p)
                    continue
                self.add("search", p, string=s)
                if outcome == "SUCCEED":
                    # The additional searches used by ExternalTests.
                    for flags in (re.I, re.U):
                        self.add("search", p, int(flags), string=s)
                    if p.isascii() and s.isascii():
                        for flags in (0, int(re.L)):
                            self.add("search", p.encode(), flags, string=s.encode())

    def visit_FunctionDef(self, node):
        # gh-94675 intentionally exercises a timeout in a child process.
        if node.name.startswith("test_") and node.name != "test_regression_gh94675":
            outer = self.env
            self.env = outer.copy()
            for stmt in node.body:
                self.visit(stmt)
            self.env = outer

    def visit_Assign(self, node):
        self.visit(node.value)
        for target in node.targets:
            if isinstance(target, ast.Name):
                self.env[target.id] = value(node.value, self.env)

    def visit_For(self, node):
        seq = value(node.iter, self.env)
        if not isinstance(seq, (tuple, str, bytes, range)) or len(seq) > 512:
            return
        names = node.target.elts if isinstance(node.target, ast.Tuple) else [node.target]
        for item in seq:
            parts = item if isinstance(node.target, ast.Tuple) else [item]
            for name, x in zip(names, parts):
                self.env[name.id] = x
            for stmt in node.body:
                if (isinstance(stmt, ast.If) and isinstance(stmt.body[0], ast.Continue)
                        and value(stmt.test, self.env)):
                    break
                self.visit(stmt)
        for stmt in node.orelse:
            self.visit(stmt)

    def visit_If(self, node):
        result = value(node.test, self.env)
        if result is None:
            self.generic_visit(node)
        else:
            for stmt in node.body if result else node.orelse:
                self.visit(stmt)

    def visit_Call(self, node):
        self.generic_visit(node)
        fn, args = node.func, node.args
        if not isinstance(fn, ast.Attribute):
            return
        if fn.attr in ("assertRaises", "assertRaisesRegex"):
            index = 1 if fn.attr == "assertRaises" else 2
            if index >= len(args) or not isinstance(args[index], ast.Attribute):
                return
            fn, args = args[index], args[index+1:]
        if fn.attr == "checkPatternError":
            self.add("compile", value(args[0], self.env))
        elif fn.attr == "checkTemplateError":
            self.add("subn", value(args[0], self.env), repl=value(args[1], self.env),
                     string=value(args[2], self.env))
        elif fn.attr == "assertMatch":
            op = args[4].attr if len(args) > 4 else "fullmatch"
            self.add(op, value(args[0], self.env), string=value(args[1], self.env))
        elif fn.attr in FUNCTIONS:
            positional = [value(a, self.env) for a in args]
            keywords = {kw.arg: value(kw.value, self.env) for kw in node.keywords}
            receiver = value(fn.value, self.env)
            try:
                if isinstance(receiver, Pattern) and fn.attr in METHODS:
                    bound = METHODS[fn.attr].bind(receiver, *positional, **keywords).arguments
                    del bound["self"]
                    self.add(fn.attr, receiver.source, receiver.flags, **bound)
                elif isinstance(fn.value, ast.Name) and fn.value.id == "re":
                    bound = FUNCTIONS[fn.attr].bind(*positional, **keywords).arguments
                    self.add(fn.attr, **bound)
            except TypeError:
                pass  # Misuses of Python call syntax have no some-lang equivalent.


def cases(root: Path):
    directory = root / "Lib/test" if (root / "Lib/test").is_dir() else root
    collector = Inputs()
    collector.table(ast.parse((directory / "re_tests.py").read_text(encoding="utf-8")))
    collector.visit(ast.parse((directory / "test_re.py").read_text(encoding="utf-8")))
    yield from collector.rows
