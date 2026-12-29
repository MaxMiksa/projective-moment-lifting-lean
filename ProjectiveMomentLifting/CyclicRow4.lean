import ProjectiveMomentLifting.CyclicData
namespace ProjectiveMomentLifting.Cyclic
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem v40_0 : valid 0 8 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel
private theorem v40_8 : valid 8 10 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel
private theorem v40_10 : valid 10 11 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel
private theorem v40_11 : valid 11 12 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel
private theorem v40_12 : valid 12 16 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel
private theorem v40_16 : valid 16 32 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel
private theorem v40_32 : valid 32 64 64 (testPoly 1 8296000 (-116830000) 108534000) = true := by decide +kernel

theorem check40 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly 1 8296000 (-116830000) 108534000) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h8 : t*64 < 8
  · exact interval _ _ _ _ v40_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h10 : t*64 < 10
  · exact interval _ _ _ _ v40_8 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h11 : t*64 < 11
  · exact interval _ _ _ _ v40_10 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h12 : t*64 < 12
  · exact interval _ _ _ _ v40_11 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h16 : t*64 < 16
  · exact interval _ _ _ _ v40_12 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v40_16 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v40_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

private theorem v41_0 : valid 0 32 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel
private theorem v41_32 : valid 32 40 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel
private theorem v41_40 : valid 40 44 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel
private theorem v41_44 : valid 44 46 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel
private theorem v41_46 : valid 46 47 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel
private theorem v41_47 : valid 47 48 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel
private theorem v41_48 : valid 48 64 64 (testPoly (-1) 755 138786000 (-108534000)) = true := by decide +kernel

theorem check41 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly (-1) 755 138786000 (-108534000)) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v41_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h40 : t*64 < 40
  · exact interval _ _ _ _ v41_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h44 : t*64 < 44
  · exact interval _ _ _ _ v41_40 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h46 : t*64 < 46
  · exact interval _ _ _ _ v41_44 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h47 : t*64 < 47
  · exact interval _ _ _ _ v41_46 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h48 : t*64 < 48
  · exact interval _ _ _ _ v41_47 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v41_48 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end ProjectiveMomentLifting.Cyclic
