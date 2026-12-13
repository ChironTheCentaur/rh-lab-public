# `feat/rests-on-oai-erh`: Replacing `lsernau/grh-lean` with `openai/math` ERH/GRH/RH

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)).

Swaps the external RH/GRH provider in `problems/rests_on_grh` (41 RH & GRH corollaries including `GRHSide.lean` Dirichlet zero-free strip, `psiAP_le_half`, effective Siegel, Lindelöf, Selberg mean square, `S(T)`, Mertens I/II/III), `problems/rests_on_grh_pkgs` (de Bruijn–Newman, Speiser, `RhKPowers`), and `problems/rests_on_grh_robin` (Nicolas, Robin 1984, Washington–Yang) from `lsernau/grh-lean` to [`openai/math`](https://github.com/openai/math) @ `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache License 2.0) via the Mathlib-only mirror [`ChironTheCentaur/oai-erh-lean`](https://github.com/ChironTheCentaur/oai-erh-lean) @ `3bc03393f7a3b12b6102ea2c1b7fb3ce3ac43204`.

> **Peer-review status:** OpenAI's Dec 11–12, 2026 release has **not yet undergone peer review** (independent Lean kernel checks were reported by Andrew Sutherland, MIT). All standalone conditional packages on `main` remain untouched.
