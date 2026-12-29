import ProjectiveMomentLifting.CyclicData
namespace ProjectiveMomentLifting.Cyclic
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem v20_0 : valid 0 4 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel
private theorem v20_4 : valid 4 5 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel
private theorem v20_5 : valid 5 6 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel
private theorem v20_6 : valid 6 8 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel
private theorem v20_8 : valid 8 16 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel
private theorem v20_16 : valid 16 32 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel
private theorem v20_32 : valid 32 64 64 (testPoly 1 2200631 (-56837000) 54637000) = true := by decide +kernel

theorem check20 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly 1 2200631 (-56837000) 54637000) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h4 : t*64 < 4
  · exact interval _ _ _ _ v20_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h5 : t*64 < 5
  · exact interval _ _ _ _ v20_4 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h6 : t*64 < 6
  · exact interval _ _ _ _ v20_5 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h8 : t*64 < 8
  · exact interval _ _ _ _ v20_6 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h16 : t*64 < 16
  · exact interval _ _ _ _ v20_8 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v20_16 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v20_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

private theorem v21_0 : valid 0 32 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel
private theorem v21_32 : valid 32 36 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel
private theorem v21_36 : valid 36 37 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel
private theorem v21_37 : valid 37 38 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel
private theorem v21_38 : valid 38 40 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel
private theorem v21_40 : valid 40 48 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel
private theorem v21_48 : valid 48 64 64 (testPoly (-1) 516 103278000 (-54637000)) = true := by decide +kernel

theorem check21 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly (-1) 516 103278000 (-54637000)) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v21_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h36 : t*64 < 36
  · exact interval _ _ _ _ v21_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h37 : t*64 < 37
  · exact interval _ _ _ _ v21_36 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h38 : t*64 < 38
  · exact interval _ _ _ _ v21_37 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h40 : t*64 < 40
  · exact interval _ _ _ _ v21_38 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h48 : t*64 < 48
  · exact interval _ _ _ _ v21_40 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v21_48 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end ProjectiveMomentLifting.Cyclic
