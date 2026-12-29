import ProjectiveMomentLifting.CyclicData
namespace ProjectiveMomentLifting.Cyclic
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem v50_0 : valid 0 16 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel
private theorem v50_16 : valid 16 17 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel
private theorem v50_17 : valid 17 18 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel
private theorem v50_18 : valid 18 20 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel
private theorem v50_20 : valid 20 24 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel
private theorem v50_24 : valid 24 32 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel
private theorem v50_32 : valid 32 64 64 (testPoly 1 19541366 (-181542000) 162001000) = true := by decide +kernel

theorem check50 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly 1 19541366 (-181542000) 162001000) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h16 : t*64 < 16
  · exact interval _ _ _ _ v50_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h17 : t*64 < 17
  · exact interval _ _ _ _ v50_16 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h18 : t*64 < 18
  · exact interval _ _ _ _ v50_17 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h20 : t*64 < 20
  · exact interval _ _ _ _ v50_18 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h24 : t*64 < 24
  · exact interval _ _ _ _ v50_20 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v50_24 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v50_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

private theorem v51_0 : valid 0 32 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel
private theorem v51_32 : valid 32 48 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel
private theorem v51_48 : valid 48 52 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel
private theorem v51_52 : valid 52 53 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel
private theorem v51_53 : valid 53 54 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel
private theorem v51_54 : valid 54 56 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel
private theorem v51_56 : valid 56 64 64 (testPoly (-1) 1586 180560000 (-162001000)) = true := by decide +kernel

theorem check51 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ev t (testPoly (-1) 1586 180560000 (-162001000)) := by
  refine closed_unit _ ?_ t ht
  intro t h0 h1
  by_cases h32 : t*64 < 32
  · exact interval _ _ _ _ v51_0 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h48 : t*64 < 48
  · exact interval _ _ _ _ v51_32 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h52 : t*64 < 52
  · exact interval _ _ _ _ v51_48 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h53 : t*64 < 53
  · exact interval _ _ _ _ v51_52 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h54 : t*64 < 54
  · exact interval _ _ _ _ v51_53 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  by_cases h56 : t*64 < 56
  · exact interval _ _ _ _ v51_54 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact interval _ _ _ _ v51_56 t (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end ProjectiveMomentLifting.Cyclic
