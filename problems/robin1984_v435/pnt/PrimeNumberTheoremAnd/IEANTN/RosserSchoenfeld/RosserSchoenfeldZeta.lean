/- rh-lab modification notice (Apache License 2.0, section 4(b)).
Source: file `PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldZeta.lean` of AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit 127b50e33f6033e2147921167a117af96d9ba4ea.
Copyright: its authors; the upstream copyright and author lines, where the file has them, are kept below.
Licensed under the Apache License, Version 2.0 (`problems/robin1984_v435/pnt/LICENSE.PrimeNumberTheoremAnd`).
Changed by rh-lab in 2026: `import Architect` dropped and `-- labkit:allow-sorry` comments added at the upstream `sorry` placeholders (`make_copy.py`); no statement or proof changed. -/
import Architect
import PrimeNumberTheoremAnd.IEANTN.ZetaDefinitions

blueprint_comment /--
\section{The zeta function bounds of Rosser and Schoenfeld}\label{rs-zeta-sec}
-/

blueprint_comment /--
In this section we formalize the zeta function bounds of Rosser and Schoenfeld.
-/

open Real

namespace RS
@[blueprint "RS_theorem_19"
  (title := "Rosser 1941, Theorem 19")
  (statement := /--
    Following \cite{rosser1941}, Theorem~19, for $T \geq 1467$ one has
    \[
    \bigl|N(T)-\tfrac{T}{2\pi}\log\tfrac{T}{2\pi e}-\tfrac78\bigr|
    \le 0.137\log T+0.443\log\log T+1.588.
    \]
    (Earlier blueprint text labelled this as Rosser--Schoenfeld Theorem~19 and
    used the project's $T\ge 2$ predicate; Rosser--Schoenfeld~(1962) has no such
    theorem, and Rosser's range is $T\ge 1467$.)
  -/)]
theorem theorem_19 :
    ∀ T ≥ (1467 : ℝ),
      |riemannZeta.N T - (T / (2 * π) * log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
        0.137 * log T + 0.443 * log (log T) + 1.588 := by
  sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it
end RS
