import Mathlib

private abbrev E669Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def e669DeterminedLines (S : Finset E669Plane) : Set (AffineSubspace ℝ E669Plane) :=
  {L | ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ ({p, q} : Set E669Plane) = L}

private noncomputable def maxLinesExactlyThree (n : ℕ) : ℕ :=
  sSup ({m | ∃ S : Finset E669Plane, S.card = n ∧
    ({L ∈ e669DeterminedLines S | ((L : Set E669Plane) ∩ (S : Set E669Plane)).ncard = 3} :
      Set (AffineSubspace ℝ E669Plane)).ncard = m} : Set ℕ)

def wishpool_target_prop : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (maxLinesExactlyThree n : ℝ) - (n : ℝ) ^ 2 / 6)
    (fun n : ℕ => (n : ℝ))
