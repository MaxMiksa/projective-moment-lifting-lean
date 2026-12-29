import ProjectiveMomentLifting.CyclicData
namespace ProjectiveMomentLifting.Cyclic
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem v30_0 : valid 0 4 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel
private theorem v30_4 : valid 4 6 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel
private theorem v30_6 : valid 6 7 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel
private theorem v30_7 : valid 7 8 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel
private theorem v30_8 : valid 8 16 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel
private theorem v30_16 : valid 16 32 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel
private theorem v30_32 : valid 32 64 64 (testPoly 1 4548437 (-85256000) 80708000) = true := by decide +kernel

theorem check30 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly 1 4548437 (-85256000) 80708000) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h4 : t*64 < 4
  · exact interval _ _ _ _ v30_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h6 : t*64 < 6
  · exact interval _ _ _ _ v30_4 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h7 : t*64 < 7
  · exact interval _ _ _ _ v30_6 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h8 : t*64 < 8
  · exact interval _ _ _ _ v30_7 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h16 : t*64 < 16
  · exact interval _ _ _ _ v30_8 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v30_16 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v30_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

private theorem v31_0 : valid 0 32 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel
private theorem v31_32 : valid 32 40 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel
private theorem v31_40 : valid 40 42 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel
private theorem v31_42 : valid 42 43 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel
private theorem v31_43 : valid 43 44 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel
private theorem v31_44 : valid 44 48 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel
private theorem v31_48 : valid 48 64 64 (testPoly (-1) 944 119490000 (-80708000)) = true := by decide +kernel

theorem check31 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly (-1) 944 119490000 (-80708000)) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v31_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h40 : t*64 < 40
  · exact interval _ _ _ _ v31_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h42 : t*64 < 42
  · exact interval _ _ _ _ v31_40 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h43 : t*64 < 43
  · exact interval _ _ _ _ v31_42 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h44 : t*64 < 44
  · exact interval _ _ _ _ v31_43 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h48 : t*64 < 48
  · exact interval _ _ _ _ v31_44 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v31_48 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end ProjectiveMomentLifting.Cyclic
