# PC-4751 · Long-time forward motion of a positive-mass BLTP charge

For every nonzero constant field, the exact longitudinal trajectory exists uniquely and moves strictly forward at every positive time when 0 < κe²/(m_b c²) ≤ 1/16. Its velocity increases to c. Its displacement lags a light ray by a finite positive limiting distance, with an O(1/t) remainder.

[Analytic solution](submission/Proof.md) · [Lean main theorem](submission/Original.lean) · [Asymptotics](submission/Asymptotic.lean) · [Local replay](check_output.txt)

The proof controls the full history. A change to invariant distance makes the transformed history derivative proportional to the earlier momentum derivative. A decreasing Bessel energy gives an integrable bound on the primitive of the kernel. The resulting self-force estimate scales with the applied field and excludes a first exit from a strictly positive acceleration interval.

## What was checked

- `BLTP.pc4751` takes arbitrary dimensionless drive E > 0 and coupling b in (0,1/16]. It proves existence, uniqueness, momentum bounds, the rest history, positive physical velocity and the terminal limit.
- `BLTP.Solution.forward`, `BLTP.Solution.deficit` and `BLTP.Solution.lag` prove strict increase, the inverse-square velocity deficit bound and existence of a finite positive position lag with an explicit remainder in dimensionless units.
- `Foundation.lean` defines the kernel by its power series. `Geometry.lean` proves the exact change of variables. `Motion.lean` constructs the global solution with an exponential weight. `Decay.lean` and `Bound.lean` prove the force bounds.
- [MotionLaw](submission/Dimensional.lean) specifies the longitudinal momentum equation in physical time with the full improper integral. `BLTP.pc4751_physical` in [Original.lean](submission/Original.lean) proves the result in physical units. Both directions of the change of variables are checked. The field-to-longitudinal reduction is explained in §1. The coupling threshold is sufficient.

## Reproduce

Use Lean 4.35.0 with the Mathlib commit specified by [lakefile.toml](lakefile.toml). In the repository root run

```sh
lake update
lake exe cache get
lake build
python -I submission/verify.py
```

The saved local replay uses the same pinned dependency cache and a fresh directory with modules compiled in the listed order. The independent Python check uses rational arithmetic. This problem is designated for expert verification and has no official checker.

## Sources

- [Physics Commons PC-4751](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4751), problem statement
- [Carley and Kiessling](https://arxiv.org/abs/2303.01720), cubic model
- [McGuigan and Kiessling](https://arxiv.org/abs/2506.08799), fourth-order truncation and discussion of the open large-time question
- [Hoang et al.](https://arxiv.org/abs/1902.06386), equations (48)–(49) and Theorem 28

Developed with OpenAI Codex (GPT-6), Lean, Mathlib and Python. Includes shared background lemmas from our companion solution to PC-5596, which addresses negative bare mass. No files from that repository are needed to run this one. See the [work log](log.md) and [redacted, timestamped tool excerpts](trace/tools.jsonl). The trace includes exploratory drafts and failed checks. The clean replay records the final files.

