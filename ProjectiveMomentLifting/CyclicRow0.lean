import ProjectiveMomentLifting.CyclicData
namespace ProjectiveMomentLifting.Cyclic
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem v00_0 : valid 0 1 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel
private theorem v00_1 : valid 1 2 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel
private theorem v00_2 : valid 2 4 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel
private theorem v00_4 : valid 4 8 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel
private theorem v00_8 : valid 8 16 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel
private theorem v00_16 : valid 16 32 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel
private theorem v00_32 : valid 32 64 64 (testPoly 1 157257 (-152000) 0) = true := by decide +kernel

theorem check00 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly 1 157257 (-152000) 0) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h1 : t*64 < 1
  · exact interval _ _ _ _ v00_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h2 : t*64 < 2
  · exact interval _ _ _ _ v00_1 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h4 : t*64 < 4
  · exact interval _ _ _ _ v00_2 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h8 : t*64 < 8
  · exact interval _ _ _ _ v00_4 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h16 : t*64 < 16
  · exact interval _ _ _ _ v00_8 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v00_16 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v00_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

private theorem v01_0 : valid 0 16 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel
private theorem v01_16 : valid 16 24 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel
private theorem v01_24 : valid 24 28 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel
private theorem v01_28 : valid 28 30 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel
private theorem v01_30 : valid 30 31 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel
private theorem v01_31 : valid 31 32 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel
private theorem v01_32 : valid 32 64 64 (testPoly (-1) 4895325 64755000 (0)) = true := by decide +kernel

theorem check01 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly (-1) 4895325 64755000 (0)) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h16 : t*64 < 16
  · exact interval _ _ _ _ v01_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h24 : t*64 < 24
  · exact interval _ _ _ _ v01_16 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h28 : t*64 < 28
  · exact interval _ _ _ _ v01_24 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h30 : t*64 < 30
  · exact interval _ _ _ _ v01_28 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h31 : t*64 < 31
  · exact interval _ _ _ _ v01_30 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v01_31 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v01_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end ProjectiveMomentLifting.Cyclic
