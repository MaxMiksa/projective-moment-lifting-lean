import ProjectiveMomentLifting.ElevatedAssemblyR
import ProjectiveMomentLifting.ElevatedAssemblyC

/-!
# Quotient bounds from elevated signed partitions

The four estimates use fixed rational margins. The general complex
estimate starts at five; the finite range admits a better bound because
it requires no repeated block.
-/

namespace ProjectiveMomentLifting.Elevated

variable {d : ℕ}

theorem real_upper (hd : d = 6 ∨ 8 ≤ d) :
    Finite.Cquot ℝ d ≤ 244799/100000 :=
  RealRange.bound (by omega) (RealRange.all_blocks hd)

theorem complex_four_upper : Finite.Cquot ℂ 4 ≤ 54919/20000 :=
  Four.bound (by decide) (by push_cast; exact Four.seedC4Top)

theorem complex_small_upper (hl : 5 ≤ d) (hu : d ≤ 24) :
    Finite.Cquot ℂ d ≤ 27319/10000 :=
  Small.bound (by omega) (Small.endpoints d ⟨hl,hu⟩).2

theorem complex_upper (hd : 5 ≤ d) :
    Finite.Cquot ℂ d ≤ 27389/10000 :=
  Large.bound (by omega) (Large.all_blocks hd)

theorem real_quotient (hd : d = 6 ∨ 8 ≤ d) :
    Finite.Cquot ℝ d < 2448/1000 :=
  lt_of_le_of_lt (real_upper hd) (by norm_num)

theorem complex_four : Finite.Cquot ℂ 4 < 2746/1000 :=
  lt_of_le_of_lt complex_four_upper (by norm_num)

theorem complex_small (hl : 5 ≤ d) (hu : d ≤ 24) :
    Finite.Cquot ℂ d < 2732/1000 :=
  lt_of_le_of_lt (complex_small_upper hl hu) (by norm_num)

theorem complex_large (hd : 25 ≤ d) :
    Finite.Cquot ℂ d < 2739/1000 :=
  lt_of_le_of_lt (complex_upper (by omega : 5 ≤ d)) (by norm_num)

theorem complex_quotient (hd : 4 ≤ d) :
    Finite.Cquot ℂ d < (if d = 4 then 2746/1000 else
      if d ≤ 24 then 2732/1000 else 2739/1000) := by
  split
  · subst d; exact complex_four
  split
  · exact complex_small (by omega) (by omega)
  · exact complex_large (by omega)

end ProjectiveMomentLifting.Elevated
