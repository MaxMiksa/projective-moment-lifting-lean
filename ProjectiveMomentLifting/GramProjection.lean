import ProjectiveMomentLifting.GramMatrix
import ProjectiveMomentLifting.GramPowers
import ProjectiveMomentLifting.JointBound

noncomputable section
open Real Set ProjectiveMomentLifting.RealIntegral
namespace ProjectiveMomentLifting.JointBound.Angular

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem vector0 : comb [(2960406872064, a0), (165059435167744, a1), (77330546425856, a2), (-1989260248875008, a3), (4838224108191744, a4), (-6039431450460160, a5), (4720919997054976, a6), (-2476697146359808, a7), (891281540251648, a8), (-218006701998080, a9), (34715011907584, a10), (-3247455928320, a11), (135310663680, a12)] = b0 := by decide +kernel

theorem component0 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b0 = 201326592000000 * projectedCoeff x 0 := by
  rw [← vector0, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt0, ← alt1, ← alt2, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector1 : comb [(-277808450371584, a1), (-491411141033984, a2), (12614436745379840, a3), (-39173545644785664, a4), (58938826565877760, a5), (-52854122356932608, a6), (30443551387549696, a7), (-11563504598253568, a8), (2883729397121024, a9), (-454581921054720, a10), (41093605310464, a11), (-1623727964160, a12)] = b1 := by decide +kernel

theorem component1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b1 = 201326592000000 * projectedCoeff x 1 := by
  rw [← vector1, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt1, ← alt2, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector2 : comb [(112749015203840, a1), (871667282739200, a2), (-34756851123879936, a3), (142233652491714560, a4), (-258439065436684288, a5), (264329035920703488, a6), (-166473172870758400, a7), (66835871568494592, a8), (-17112045297074176, a9), (2697042450186240, a10), (-237697567145984, a11), (8930503802880, a12)] = b2 := by decide +kernel

theorem component2 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b2 = 201326592000000 * projectedCoeff x 2 := by
  rw [← vector2, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt1, ← alt2, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector3 : comb [(-578423328079872, a2), (52989662813224960, a3), (-299218133040758784, a4), (665248844268699648, a5), (-777476835561701376, a6), (536410399290425344, a7), (-228607074553036800, a8), (60482730858905600, a9), (-9605721463521280, a10), (831267683614720, a11), (-29768346009600, a12)] = b3 := by decide +kernel

theorem component3 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b3 = 201326592000000 * projectedCoeff x 3 := by
  rw [← vector3, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt2, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector4 : comb [(120836639948800, a2), (-46733345417068544, a3), (394877160093908992, a4), (-1105954088452882432, a5), (1489032239839707136, a6), (-1133794254644576256, a7), (516640161487650816, a8), (-142204572397731840, a9), (22906668993085440, a10), (-1957972822671360, a11), (66978778521600, a12)] = b4 := by decide +kernel

theorem component4 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b4 = 201326592000000 * projectedCoeff x 4 := by
  rw [← vector4, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt2, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector5 : comb [(22388484656332800, a3), (-331866812293578752, a4), (1233533819784527872, a5), (-1937561280537690112, a6), (1651379152369483776, a7), (-813509658666860544, a8), (234734310842695680, a9), (-38574728763015168, a10), (3272949371535360, a11), (-107166045634560, a12)] = b5 := by decide +kernel

theorem component5 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b5 = 201326592000000 * projectedCoeff x 5 := by
  rw [← vector5, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector6 : comb [(-4513127425114112, a3), (172188202860281856, a4), (-929344283669954560, a5), (1725731435905548288, a6), (-1688974751886213120, a7), (914899303285653504, a8), (-279276817348558848, a9), (47078234456064000, a10), (-3981999264595968, a11), (125027053240320, a12)] = b6 := by decide +kernel

theorem component6 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b6 = 201326592000000 * projectedCoeff x 6 := by
  rw [← vector6, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt3, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector7 : comb [(-50086832313991168, a4), (463869163463507968, a5), (-1020607035172978688, a6), (1207517223360921600, a7), (-739246128082452480, a8), (241486083820879872, a9), (-41984801272627200, a10), (3553335082057728, a11), (-107166045634560, a12)] = b7 := by decide +kernel

theorem component7 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b7 = 201326592000000 * projectedCoeff x 7 := by
  rw [← vector7, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector8 : comb [(6208083739017216, a4), (-145523897939263488, a5), (357440383993511936, a6), (-584388224500629504, a7), (424498359629905920, a8), (-150670929926553600, a9), (27169259630100480, a10), (-2308454960824320, a11), (66978778521600, a12)] = b8 := by decide +kernel

theorem component8 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b8 = 201326592000000 * projectedCoeff x 8 := by
  rw [← vector8, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt4, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector9 : comb [(25588360986755072, a5), (-38582848319389696, a6), (176078226630639616, a7), (-167943219284279296, a8), (66156570662666240, a9), (-12447448554864640, a10), (1064922442383360, a11), (-29768346009600, a12)] = b9 := by decide +kernel

theorem component9 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b9 = 201326592000000 * projectedCoeff x 9 := by
  rw [← vector9, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector10 : comb [(-1878248120123392, a5), (-23155296461389824, a6), (-25594267841855488, a7), (42998176537378816, a8), (-19398158031257600, a9), (3833733286723584, a10), (-331159470653440, a11), (8930503802880, a12)] = b10 := by decide +kernel

theorem component10 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b10 = 201326592000000 * projectedCoeff x 10 := by
  rw [← vector10, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt5, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector11 : comb [(10360674194554880, a6), (-651445535768576, a7), (-6270866886230016, a8), (3408144346906624, a9), (-712920747540480, a10), (62334947016704, a11), (-1623727964160, a12)] = b11 := by decide +kernel

theorem component11 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b11 = 201326592000000 * projectedCoeff x 11 := by
  rw [← vector11, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring

theorem vector12 : comb [(-1377271440998400, a6), (524261387141120, a7), (377298021777408, a8), (-271040226000896, a9), (60548894556160, a10), (-5371590098944, a11), (135310663680, a12)] = b12 := by decide +kernel

theorem component12 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (π/6)) :
    oddEval x b12 = 201326592000000 * projectedCoeff x 12 := by
  rw [← vector12, coeffAngles hx]
  simp only [odd_cons, odd_nil, ← alt6, ← alt7, ← alt8, ← alt9, ← alt10, ← alt11, ← alt12, odd_alt, radialCoeff]
  generalize (√3*cos x-sin x)/2 = u
  generalize (cos x-√3*sin x)/2 = v
  generalize (cos x+√3*sin x)/2 = w
  generalize (√3*cos x+sin x)/2 = y
  push_cast
  ring


end ProjectiveMomentLifting.JointBound.Angular
