# Training and evaluation record

[Reproduce the selected path](README.md) · [Machine-readable ledger](experiments.json) · [Data and masks](DATA.md)

## How to read this record

The experiments started from the post-trained Qwen4-35B-A3B model available on Tinker. “Qwen” means the original model without a project LoRA. The Inkling comparisons used thinkingmachines/Inkling-2-Mini. The compiler snapshot was 3984560. Run plans, recorded optimizer steps, per-example receipts, saved evaluation scores and the project session history were cross-checked. The session history stays private.

The selected path is **Q15 → Q16 epoch 1 → Q23 → Q24 → Q25 → Q27**. The published trainer replays only that path. The ledger covers all 27 local Qwen training plans, including a stopped extension. I01 to I06 are six Inkling stages in three jobs. I02 and I03 shared one optimizer. I04 to I06 shared another.

- E1 refers to the first epoch sampler. Other parents refer to the end of the named run. Each Qwen handoff starts a new optimizer.
- Dev is the same 24 development programs at effort none. Lists report successive epochs, except Q27 where the checkpoints are steps 8 and 16.
- The 48-task test adds 24 held-out programs, 12 combined features and 12 module, FFI or View projects. The 72-task score adds 24 exported functions. The 96-task score adds another 24 crosschecks. Compare scores only within a common panel.
- General is a 30-task coding test, ten each for Python, C++ and Rust. A pair of numbers gives effort none followed by high. The development subset at high effort repeats eight development tasks.
- Direct coding uses a single answer at temperature zero. The local grader checks, runs and compares output. The model receives no compiler feedback. The agent tests allow tools and repeated repairs. Scores on different task sets should stay separate.
- The experiments reuse questions across model selection. Several additions target weaknesses observed in earlier answers. Small differences and single-seed comparisons do not establish general superiority.

## Run inventory

The [ledger](experiments.json) includes the training recipe, recorded inputs, supervised targets, per-epoch counts, schedule length and mean logged loss. The mean weights each update by its recorded coefficient sum. Loss values use different mixtures and cannot rank unrelated runs. For the stopped Q21 run only completed updates count toward the totals.

| ID | Parent | Recipe | Rank | Updates | Peak LR | Dev / 24 | Other results or purpose |
| --- | --- | --- | ---: | ---: | ---: | --- | --- |
| Q01 | Qwen | Original mixed baseline | 32 | 72 | 0.0002 | 11 | 9/48, agent 16/18 |
| Q02 | Qwen | Pure SFT | 32 | 216 | 0.0002 | 14,17,15 | Three-epoch schedule |
| Q03 | Qwen | Pure SFT | 32 | 72 | 0.0002 | 11 | One-epoch control |
| Q04 | Qwen | Pure SFT | 64 | 216 | 0.0002 | 16,18,18 | Higher rank |
| Q05 | Q01 | Pure SFT after mixed | 32 | 144 | 0.0002 | 15,14 | Start from Q01 weights |
| Q06 | Qwen | Higher LR SFT | 32 | 216 | 0.0004 | 18,15,16 | E1 selected |
| Q07 | Qwen | 112 extra pairs, 5x | 64 | 300 | 0.00027 | 19,18,19,18 | E1 selected for file requests |
| Q08 | Q06 E1 | 158 extra pairs, 7x | 32 | 154 | 0.00018 | 21,21 | E1 scored 27/48 and agent 0/18 |
| Q09 | Q07 E1 | File requests, openings | 64 | 77 | 0.00014 | 19 | Working files 5/8 |
| Q10 | Q08 E1 | File requests, full traces | 32 | 70 | 0.000115 | 21 | Working files 7/8 |
| Q11 | Q08 E1 | Verified workflows, openings | 32 | 77 | 0.00013 | 20 | Working files 8/8 |
| Q12 | Q10 | Workflows, both ends | 32 | 77 | 6.8e-05 | 18 | Working files 7/8 |
| Q13 | Q08 E1 | Mask scripted skips, both ends | 32 | 77 | 0.000125 | 21 | Working files 8/8 |
| Q14 | Q08 E1 | Full traces and practice | 32 | 70 | 0.000125 | 22 | 26/48 and agent 16/18. General 3/30 and 0/30 |
| Q15 | Qwen | Full coverage and general replay | 32 | 70 | 0.0001 | 8 | 9/72. General 15/30 and 24/30 |
| Q16 | Q15 | Short windows and extra high-effort answers | 32 | 156 | 0.00024 | 21,20 | E1 46/96. E2 43/72. Used E1 |
| Q17 | Q14 | General replay on Q14 | 32 | 78 | 0.00013 | 17 | General 14/30 and 22/30 |
| Q18 | Q16 E1 | Guide examples | 32 | 78 | 8.5e-05 | 21 | 55/96. General 15/30 and 16/30 |
| Q19 | Qwen | Full coverage, higher rank | 64 | 70 | 0.0001 | 7 | 9/72. General 14/30 and 24/30 |
| Q20 | Q19 | Short windows, higher rank | 64 | 156 | 0.00024 | 18,21 | 40/72 and 43/72. No consistent advantage |
| Q21 | Q20 | Extra short-window epoch | 64 | 9 | 6e-05 | — | Stopped. 9 confirmed, 10 submitted, no sampler |
| Q22 | Q15 | 124 applied programs | 32 | 78 | 0.00024 | 20 | 52/96. General 16/30 and 20/30 |
| Q23 | Q16 E1 | Language lessons | 32 | 24 | 9e-05 | 20 | 47/96. Names 12/12. Explanations 4/8 |
| Q24 | Q23 | Concept review | 32 | 12 | 8e-05 | 20 | 44/96. Explanations 6/8. General 16/30 and 20/30 |
| Q25 | Q24 | Source completion | 32 | 78 | 8e-05 | 21 | 53/96. Explanations 3/8. General 13/30 and 18/30 |
| Q26 | Qwen | One mixed pass from scratch | 32 | 78 | 0.0002 | 13 | 25/96. Explanations 7/8. General 15/30 and 18/30 |
| Q27 | Q25 | Short review | 32 | 16 | 5e-05 | 18,19 | Updates 8 and 16 scored 56/96 and 52/96 |
| I01 | Inkling | SFT | 32 | 72 | 0.0002 | 13 | Held out 10/24. General 9/30 |
| I02 | Inkling | Mixed | 32 | 78 | 0.0002 | 15 | Held out 13/24. General 14/30 |
| I03 | I02 | Lessons | 32 | 18 | 9e-05 | 18 | Held out 17/24. General 20/30 |
| I04 | Inkling | Mixed for screen | 32 | 78 | 0.0002 | — | First part of I05. No separate test |
| I05 | I04 | Lessons for screen | 32 | 18 | 9e-05 | 13 | Held out 12/24. General 15/30 and 19/30 |
| I06 | I05 | Source completion | 32 | 78 | 8e-05 | 20 | Held out 15/24. General 12/30 and 22/30 |

## Early trials and agent retention

Q01 combined 2,062 direct answers with 72 long windows. The trace weight was 50% over the epoch. Individual updates ranged from 0.8% to 98.7% trace weight. The unmodified model passed 0 of the first 12 development problems. Q01 and Q03 each passed 6 of these 12 and the same 11 of the full 24.

Q02 to Q08 tested SFT duration, peak learning rate, adapter rank, a mixed initialization and extra weighted practice. Q08 E1 solved 27/48 direct programs. In an OpenCode control it made no tool call on 22 requests across 18 projects. The loss of tool use describes this particular sampler. Other SFT runs retained some tool use.

Q09 to Q14 changed the trace budget and included examples of writing files, verified workflows and masking scripted decisions to skip thinking. The following tests used a single write tool or actual OpenCode with two different protocols. Each two-request task required both requests to succeed.

| Model | Working files / 8 | OpenCode first protocol / 8 | Changes / 4 | OpenCode second protocol / 8 | Changes / 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Q01 | 3 | 7 | 2 | 6 | 4 |
| Q07 E1 | 0 | 6 | — | — | — |
| Q08 E1 | — | 0 | — | 0 | 0 |
| Q09 | 5 | 5 | — | — | — |
| Q10 | 7 | 7 | 3 | 7 | 4 |
| Q11 | 8 | 6 | 3 | 6 | 2 |
| Q12 | 7 | — | — | 7 | 3 |
| Q13 | 8 | 7 | 3 | 7 | 3 |
| Q14 | 3 | 7 | 4 | 7 | 4 |

Q01 and Q14 each passed 16/18 projects on the final comparison. Q14 improved the direct total from 9/48 to 26/48. On four additional View questions Q14 passed 0/4 unaided and 4/4 with API guides. Its general coding fell to 3/30 at effort none and 0/30 at high. The original model scored 19/30 and 22/30. At high effort Q14 returned no visible answer on any of those 30 questions.

In a sequential OpenCode project with access to the same guides and skill, Qwen passed six releases and Q14 passed none. A second Q14 session failed the first two. With a read-only survey by the original model first, Q14 passed eight successive releases. The survey transferred repository context and changed the initial conditions. This comparison cannot measure independent agent quality.

## General replay, rank and duration

Q15 added verified programming answers, OpenCode repairs and NVIDIA replay. It kept all eligible GUI targets. The first supervised decision to start or skip thinking received the same weight. Later reasoning and the closing token received quarter weight. This addressed the earlier imbalance between a reasoning start and an immediate close. Several changes occurred together.

Q15 at update 35 passed 5/24 development, 1/8 high development and 12/30 general at effort none. Its final sampler passed 8/24, 2/8 and 15/30 respectively. Q16 moved to short trace windows and raised the loss share of programs and alternate answers to 55%. Q17 tried the same type of recovery on Q14. Q18 emphasized guide examples. Q19 and Q20 repeated Q15 and Q16 at rank 64. Q21 stopped after nine confirmed updates. The tenth request had been submitted. No final sampler was used.

| Run | 72 programs | General none | General high | Sequential releases | Output tokens on attempted releases |
| --- | ---: | ---: | ---: | ---: | ---: |
| Qwen | — | 19/30 | 22/30 | 6/6 | 127,141 |
| Q15 | 9 | 15/30 | 24/30 | 5/6 | 85,577 |
| Q16 E1 | 36 | 20/30 | 21/30 | 6/6 | 81,034 |
| Q16 E2 | 43 | 16/30 | 20/30 | 4/6 | 157,040 |
| Q18 | 46 | 15/30 | 16/30 | — | — |
| Q19 | 9 | 14/30 | 24/30 | — | — |
| Q20 E1 | 40 | 15/30 | 18/30 | 6/6 | 166,635 |
| Q20 E2 | 43 | 14/30 | 23/30 | 2/3 | 80,557 |
| Q22 | 45 | 16/30 | 20/30 | 6/6 | 119,829 |

Q20 E2 was stopped after three releases. Its peak input exceeded 200,000 tokens. Q16 E1 also finished all eight releases in a separate extended check. The corresponding rank 32 and 64 training losses differed by less than 0.3% on each of the three matched phases. Higher rank gave no consistent improvement on agent tasks.

Q22 started from Q15 and used 124 additional applied programs. On a new 24-task crosscheck Q16 E1, Q18 and Q22 scored 10, 9 and 7 respectively. On nine View questions the general and applied samplers both scored zero without guidance. A short API sheet raised those results to 7 and 8 respectively. Additional practice did not produce a broad improvement.

## Language understanding and completion

Q16 E1 could write programs while failing to identify the language in anonymous snippets. Q23 added 730 new questions and a subset of earlier training batches. Q24 added 197 short lessons and repeated 105 identification or contrast examples. The name “step 36” counts only the combined 24 and 12 lesson updates. The explanation rubric required the requested distinctions, including the concrete generator frame type. The edit verdict counts only the leading answer.

| Checkpoint | Identify / 12 | Other languages / 12 | Output / 16 | Edit / 12 | Explain / 8 | With skill / 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Q16 E1 | 0 | 12 | 8 | 6 | 1 | 4 |
| Q23 update 12 | 12 | 12 | 8 | 8 | 3 | 5 |
| Q23 update 24 | 12 | 12 | 9 | 8 | 4 | 4 |
| Q24 | 12 | 12 | 10 | 10 | 6 | 7 |
| Q25 | 12 | 12 | 9 | 7 | 3 | 5 |
| Q26 | 12 | 12 | 11 | 7 | 7 | 7 |
| Q27 update 8 | 12 | 12 | 11 | 7 | 7 | 6 |
| Q27 update 16 | 12 | 11 | 10 | 7 | 7 | 6 |

Q23 and Q24 both passed six sequential releases. They used 121,931 and 87,926 output tokens, respectively. In a separate note-correction test Q16 E1 passed 5/5 and Q24 passed 4/5. On 18 functions, Q24 passed 12 without thinking and 3 at high effort. With guides the counts became 12 and 15. On the corresponding high-effort functions, unmodified Qwen passed 17 in Python, 18 in C++, 18 in Rust and 16 in OCaml. On eight full programs Q24 scored zero with and without guides. These different levels of guidance limit comparisons across languages. The Zig control was discontinued after excessive compiler memory use. No Zig score was retained.

Q25 added 7,510 tasks from a source-file split. Continuation, infill, implementation and distilled repairs received 20%, 15%, 10% and 5% of total loss. A total of 1,107 continuation examples included an assistant prefix with zero weight. Q26 used one fresh adapter, a combined dataset and only short GUI windows. It used 15.47M inputs compared with 49.37M across the path to Q25. It also changed the learning rate schedule, data exposures and loss distribution. This trial cannot isolate the effect of starting with fresh weights.

Q27 reviewed 716 interpretation questions and replayed earlier programs, completion tasks and verified agent repairs. General programming contributed 28% of loss, including 10% from 113 previously unused NVIDIA exercises. The three final samplers used matched prompts, reasoning settings and limits. Each received one attempt. Held-out source loss averages per-example negative log likelihood on 48 reference answers.

| Metric | Q24 | Q25 | Q26 | Q27 step 8 | Q27 step 16 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Independent programs / 96 | 44 | 53 | 25 | 56 | 52 |
| Development / 24 | 20 | 21 | 13 | 18 | 19 |
| Development high / 8 | 6 | 4 | 5 | 5 | 5 |
| General none / 30 | 16 | 13 | 15 | 15 | 16 |
| General high / 30 | 20 | 18 | 18 | 21 | 22 |
| Short instructions / 12 | 11 | 11 | 11 | 11 | 11 |
| First tool action / 8 | 8 | 8 | 8 | 8 | 8 |
| In-memory workflows / 6 | 6 | 6 | 6 | 5 | 6 |
| Mean source loss | 0.5344 | 0.4141 | 0.4409 | 0.4128 | 0.4104 |

Step 8 gained eight programs and lost five against Q25. Step 16 gained seven and lost eight. Step 16 reduced general high-effort output from 121,503 to 101,648 tokens and limit hits from six to three. On six additional explanation questions Q25 and both Q27 samplers scored 3/6. They all incorrectly allowed dropping an unjoined task on a normal exit. Recovery on familiar questions did not transfer uniformly. Neither review sampler has a long-session agent score.

## Free proxy and transfer checks

I01 to I03 checked whether a smaller model tracked basic changes. The first 12 tasks went from 0 to 6 on both models after SFT. The mixed proxy identified 0/12 anonymous programs. The lessons raised the count to 12/12. General coding improved on Inkling during the lessons but fell on Qwen. I04 to I06 repeated the proxy over three stages to screen source completion. General none fell from 15 to 12, high rose from 19 to 22 and reference loss fell from 0.432 to 0.360. The in-memory workflow improved from 3/6 to 6/6. The proxy can flag large failures. It cannot predict small Qwen improvements.

The final transfer check compared unmodified Qwen to Q27 step 16 at effort none. For 32 short translations across English, Chinese, French and Russian, one grader preferred the original in five cases and the adapter in four. The other 23 were ties, including ten identical translations. For ten matched coding problems per language, Java went from 5 to 4 and C# went from 4 to 5. Each language had 487 original test cases. Both models were retested on two extra integer-overflow cases after inspection. That follow-up changed the combined review score from 11/20 to 9/20. The original remained at 9/20. Some Java and multilingual text appeared incidentally in replay. These small tests give limited evidence about forgetting.
