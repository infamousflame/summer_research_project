module

import Mathlib.Computability.Language
import QueryModel.Deterministic
import QueryModel.Nondeterministic

open QueryModel.Deterministic
open QueryModel.Nondeterministic

/-!
Formalises the original conjecture from Marc's project proposal.
-/

theorem certificate_width_conjecture : ∀ L : Language Bool, ∀ n : Nat, DwidL L n ≤ cert0 (langSlice L n) + cert1 (langSlice L n) - 1 := sorry
