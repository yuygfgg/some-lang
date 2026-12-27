#!/usr/bin/env python3
"""Build the private Unicode 16 grapheme tables for view.

Save these four files from https://www.unicode.org/Public/16.0.0/ucd/
in one directory, with no subdirectories. Run this script with that path.

    auxiliary/GraphemeBreakProperty.txt
    auxiliary/GraphemeBreakTest.txt
    emoji/emoji-data.txt
    DerivedCoreProperties.txt

The compiler and runtime use only the generated some-lang source.
"""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "packages/view/core/grapheme_data.lang"
START = ("Start", False, "", "")


def records(path):
    for line in path.read_text(encoding="utf-8").splitlines():
        data = line.split("#", 1)[0].strip()
        if data:
            yield [part.strip() for part in data.split(";")]


def properties(directory):
    count = 0x110000
    breaks = ["Other"] * count
    conjuncts = ["None"] * count
    pictures = [False] * count
    for name in ("GraphemeBreakProperty", "DerivedCoreProperties", "emoji-data"):
        path = directory / (name + ".txt")
        header = path.read_text(encoding="utf-8")[:1024]
        if "16.0" not in header:
            raise ValueError(f"Expected Unicode 16 data in {path}")
        for points, prop, *rest in records(path):
            if name == "GraphemeBreakProperty":
                table, value = breaks, prop
            elif prop == "InCB":
                table, value = conjuncts, rest[0]
            elif prop == "Extended_Pictographic":
                table, value = pictures, True
            else:
                continue
            bounds = points.split("..")
            low, high = int(bounds[0], 16), int(bounds[-1], 16)
            table[low:high+1] = [value] * (high - low + 1)
    classes = {}
    ids = bytes(classes.setdefault(row, len(classes)) for row in zip(breaks, conjuncts, pictures))
    return ids, list(classes)


def transition(state, properties):
    """UAX #29 revision 45, extended grapheme clusters, GB1 through GB999."""
    prev, odd, emoji, indic = state
    curr, conjunct, picture = properties
    controls = ("CR", "LF", "Control")
    if prev == "Start":
        join = False
    elif prev == "CR" and curr == "LF":
        join = True
    elif prev in controls or curr in controls:
        join = False
    else:
        join = (
            (prev == "L" and curr in ("L", "V", "LV", "LVT")) or
            (prev in ("LV", "V") and curr in ("V", "T")) or
            (prev in ("LVT", "T") and curr == "T") or
            curr in ("Extend", "ZWJ", "SpacingMark") or prev == "Prepend" or
            (indic == "Linked" and conjunct == "Consonant") or
            (emoji == "Joined" and picture) or
            (odd and curr == "Regional_Indicator")
        )

    odd = curr == "Regional_Indicator" and not odd
    if picture:
        emoji = "Picture"
    elif emoji == "Picture" and curr == "ZWJ":
        emoji = "Joined"
    elif curr != "Extend" or emoji != "Picture":
        emoji = ""
    if conjunct == "Consonant":
        indic = "Consonant"
    elif conjunct == "Linker" and indic:
        indic = "Linked"
    elif conjunct != "Extend":
        indic = ""
    return (curr, odd, emoji, indic), not join


def machine(classes):
    states = [START]
    transitions = []
    for state in states:
        for properties in classes:
            next_state, boundary = transition(state, properties)
            if next_state not in states:
                states.append(next_state)
            transitions.append(2 * states.index(next_state) + boundary)
    return transitions


def verify(directory, ids, width, transitions):
    tests = directory / "GraphemeBreakTest.txt"
    cases = 0
    for [line] in records(tests):
        state = 0
        fields = line.split()
        for marker, code in zip(fields[::2], fields[1::2]):
            step = transitions[state * width + ids[int(code, 16)]]
            if bool(step & 1) != (marker == "\u00f7"):
                raise ValueError(f"Unexpected boundary at {code} in {line}")
            state = step // 2
        cases += 1
    if not cases:
        raise ValueError(f"No test cases in {tests}")
    print(f"{cases} grapheme tests passed")


def blocks(data, width):
    unique = {}
    indices = []
    for i in range(0, len(data), width):
        block = tuple(data[i:i+width])
        indices.append(unique.setdefault(block, len(unique)))
    return indices, [value for block in unique for value in block]


def table(name, values, digits):
    if max(values) >= 64**digits:
        raise ValueError(f"{name} no longer fits in {digits} digits")
    text = "".join(chr(48 + ((value >> shift) & 63))
                   for value in values for shift in reversed(range(0, 6 * digits, 6)))
    return f'export fn {name}() -> &[u8] {{ r#"{text}"# }}\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    ids, classes = properties(args.directory)
    transitions = machine(classes)
    verify(args.directory, ids, len(classes), transitions)
    nodes, leaves = blocks(ids, 16)
    pages, nodes = blocks(nodes, 16)
    index, pages = blocks(pages, 16)
    source = (
        "// Generated by tools/generate-view-graphemes.py from Unicode 16.0.0.\n"
        "// See Unicode.LICENSE. Each printable digit starting at '0' holds six bits.\n"
        f"export fn classes() -> usize {{ {len(classes)} }}\n"
        + table("ascii", ids[:128], 1)
        + table("index", index, 1)
        + table("pages", pages, 2)
        + table("nodes", nodes, 2)
        + table("leaves", leaves, 1)
        + table("transitions", transitions, 1)
    )
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != source:
            raise SystemExit(f"Regenerate {OUTPUT}")
    else:
        OUTPUT.write_text(source, encoding="utf-8")


if __name__ == "__main__":
    main()
