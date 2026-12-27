# PC-4751 work log

All times UTC, 2026-12-26. This repository builds on our same-session [PC-5596 calculation](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5596). It includes self-contained source files.

- 17:26–17:29. Searched the official index and `gh issue list -R OpenRSI-Foundation/physics-commons --state all --search '"PC-4751" OR "PC-004751"'`. Found no same-number result. Downloaded and read the primary sources listed in README.md using curl and pdftotext. Verified the sign and normalization against equations (48)–(49) of arXiv:1902.06386. Theorem 28 uses a continuous applied force switched on from zero, so I checked the initial-value construction independently for abrupt release.
- 17:28–17:31. An absolute constant bound on the normalized self-force would not suffice as the field becomes arbitrarily weak. Reused the regular series proof, rational barriers, relativistic kinematics and integral estimates from PC-5596. Reworked the fixed point for independent drive and coupling with a negative feedback sign. The global construction and uniqueness passed. The old primitive decay bound proportional to 1/z was insufficient for absolute integration. Proved the modified decreasing energy, giving decay proportional to z to the power −3/2. The first attempt had a Lean tokenization error between the absolute value and multiplication signs.
- 17:31–17:33. Proved the history estimate |R'| ≤ 2E including the static tail, continuity at zero, the integral bound |G| ≤ 7E and first-contact contradiction. Compiled with `lean -j1 -o Module.olean Module.lean`. Began a fresh replay using an empty build directory.
- 17:33–17:35. The terminal-velocity proof initially needed positivity of momentum made explicit. After adding it the full theorem passed. Wrote an additional argument for the finite lag to a light ray and a standard-library fraction check. Running `python -I verify.py` gave a modified initial energy upper bound of 63917/97000 and relative correction at most 7/16.


- 17:35–17:36. Resolved a composition rewrite and made the sign of a quotient explicit in the lag comparison. Replayed seven modules from source in a fresh directory. The 42 axiom reports use only propext, Classical.choice and Quot.sound. The independent scalar check also passed. Rechecked the issue tracker with no match for this number. No official checker is supplied.

## 2026-12-27 · Full statement replay

Proved both directions of the time, velocity and momentum transformations, including the improper integral. Added BLTP.pc4751_physical for the dimensional problem. Rebuilt all 9 modules in an empty directory using Lean 4.35.0, four threads and the pinned Mathlib cache. Compared sources byte for byte. All 43 dependency reports used only standard axioms. The independent arithmetic checks passed. No official checker is provided.
