import ProjectiveMomentLifting.CyclicData

/-! Integer arithmetic for the even Legendre modes and their aliased multipliers. -/
namespace ProjectiveMomentLifting.Cyclic

def fact : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*fact n

def bin (n i : ℕ) : ℤ := (fact n / (fact i * fact (n-i)) : ℕ)

def central (k : ℕ) := bin (2*k) k

def leg (k : ℕ) : List ℤ :=
  (List.range (k+1)).map fun i =>
    (-1:ℤ)^(k-i) * bin (2*k) (k-i) * bin (2*k+2*i) (2*k)

def frequency (j : ℕ) : ℤ :=
  match j % 12 with
  | 0 => 1000
  | 1 | 11 => 1193
  | 2 | 10 => 880
  | _ => 0

def totalInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => totalInt f n + f n

/-- The denominator is 1000 times the square of the Legendre scale. -/
def multiplierNum (k : ℕ) :=
  1000*(4^k + 2*(-1:ℤ)^k * central k)^2 +
  8*totalInt (fun i => frequency (i+1)*central (k-2*(i+1))*central (k+2*(i+1))) (k/2)

def radial : List ℤ :=
  [-75,400,-375,32,0,-984,0,5600,0,-12040,0,11088,0,-3696]

def common : ℤ := fact 78

def primitive (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c * (common / (n+1:ℤ)) + primitive (n+1) p

def productMoment (n step : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c * primitive n radial + productMoment (n+step) step p

def energyNum (k : ℕ) := (4*(k:ℤ)+1) * (productMoment 0 2 (leg k))^2

def factor : ℤ := fact 64

def weightNum (k : ℕ) := energyNum k * 1000 * scale * 1000000000 * factor
def weightDen (k : ℕ) := (50*common)^2 * multiplierNum k * 2 * 4^k
def weight (k : ℕ) := weightNum k / weightDen k

def chord (k : ℕ) :=
  let a := (-1:ℤ)^k * central k
  combine 1 (-1) [a,4^k-a] (leg k)

def assemble : ℕ → List ℤ
  | 0 => []
  | n+1 => combine 1 (weight (n+2)) (assemble n) (chord (n+2))

def remainderNum :=
  productMoment 0 1 radial * common * 4^64 -
    totalInt (fun i => energyNum (i+2) * 4^(64-2*(i+2))) 31

def remainderDen := (50 * common)^2 * 4^64

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem residual_check :
    0 < remainderNum ∧ remainderNum * 1000000 < 49 * remainderDen := by decide +kernel

theorem exact_assembly : assemble 31 = coeffs.map (factor * ·) := by decide +kernel

end ProjectiveMomentLifting.Cyclic
