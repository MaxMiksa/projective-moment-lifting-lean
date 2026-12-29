import ProjectiveMomentLifting.CyclicRow0
import ProjectiveMomentLifting.CyclicRow1
import ProjectiveMomentLifting.CyclicRow2
import ProjectiveMomentLifting.CyclicRow3
import ProjectiveMomentLifting.CyclicRow4
import ProjectiveMomentLifting.CyclicRow5

namespace ProjectiveMomentLifting.Cyclic

def Envelope (l u w c d : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    -c + l*t ≤ 1000000000 * defect t + w*t^2 ∧
    1000000000 * defect t + w*t^2 ≤ d + u*t

theorem scaled (t : ℝ) : (scale:ℝ) * (1000000000 * defect t) = ev t coeffs := by
  unfold defect
  have h := scale_pos.ne'
  field_simp
  ring

theorem certify (l u w c d : ℤ)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ ev t (testPoly 1 c (-l) w))
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ ev t (testPoly (-1) d u (-w))) :
    Envelope l u w c d := by
  intro t ht
  have e := hl t ht
  have f := hu t ht
  simp only [testPoly, ev_combine, ev, Int.cast_neg, Int.cast_one] at e f
  constructor <;> apply le_of_mul_le_mul_left _ scale_pos <;> linarith [scaled t]

theorem envelope0 : Envelope 152000 64755000 0 157257 4895325 := by
  simpa only [Int.cast_ofNat, Int.cast_zero] using
    certify 152000 64755000 0 157257 4895325 check00 check01

theorem envelope1 : Envelope 52777000 101069000 50834000 1943307 266 := by
  simpa only [Int.cast_ofNat, Int.cast_zero] using
    certify 52777000 101069000 50834000 1943307 266 check10 check11

theorem envelope2 : Envelope 56837000 103278000 54637000 2200631 516 := by
  simpa only [Int.cast_ofNat, Int.cast_zero] using
    certify 56837000 103278000 54637000 2200631 516 check20 check21

theorem envelope3 : Envelope 85256000 119490000 80708000 4548437 944 := by
  simpa only [Int.cast_ofNat, Int.cast_zero] using
    certify 85256000 119490000 80708000 4548437 944 check30 check31

theorem envelope4 : Envelope 116830000 138786000 108534000 8296000 755 := by
  simpa only [Int.cast_ofNat, Int.cast_zero] using
    certify 116830000 138786000 108534000 8296000 755 check40 check41

theorem envelope5 : Envelope 181542000 180560000 162001000 19541366 1586 := by
  simpa only [Int.cast_ofNat, Int.cast_zero] using
    certify 181542000 180560000 162001000 19541366 1586 check50 check51

end ProjectiveMomentLifting.Cyclic
