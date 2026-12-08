import Mathlib

/-!
# MassGapLocality.AKLTCert — Pure-Kernel Integer SOS Certificates for 4-Site Open AKLT (`γ₃ ≥ 4/9`)

Uses pure total `List.getD` indexing (zero `panic!`, zero `native_decide`, zero `sorry`) so Lean 4.34.1
and the independent Rust `nanoda_bin` kernel verify all four reversal-split integer certificates
(`A+` dim 14, `A-` dim 6, `B+` dim 10, `B-` dim 9) directly by `decide`.
-/

namespace MassGapLocality.AKLTCert

abbrev Word4 := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- Pure total 2D integer lookup with default `0`. -/
def get2 (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

/-- Pure total 1D integer lookup with default `0`. -/
def get1 (v : List Int) (i : Nat) : Int :=
  v.getD i 0

/-- Integer scaled 2-site AKLT projection `6 * pAKLT(a,b; c,d)`. -/
def pAKLT6 (a b c d : Fin 3) : Int :=
  (if a = c ∧ b = d then 3 else 0) +
  (if a = d ∧ b = c then 3 else 0) -
  (if a = b ∧ c = d then 2 else 0)

/-- Evaluate `6 * H₄` entry between two `Word4` configurations. -/
def h4Entry6 (x y : Word4) : Int :=
  (if x.2.2.1 = y.2.2.1 ∧ x.2.2.2 = y.2.2.2 then pAKLT6 x.1 x.2.1 y.1 y.2.1 else 0) +
  (if x.1 = y.1 ∧ x.2.2.2 = y.2.2.2 then pAKLT6 x.2.1 x.2.2.1 y.2.1 y.2.2.1 else 0) +
  (if x.1 = y.1 ∧ x.2.1 = y.2.1 then pAKLT6 x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2 else 0)

/-- Sum over `Fin 3` without list recursion. -/
def sum3 (f : Fin 3 → Int) : Int := f 0 + f 1 + f 2

/-- Sum over all 81 configurations of 4 spin-1 sites (recursion depth 4, zero `List.flatMap`). -/
def sumWord4 (f : Word4 → Int) : Int :=
  sum3 fun a => sum3 fun b => sum3 fun c => sum3 fun d => f (a, b, c, d)

/-- Apply `6 * H₄` to a basis vector descriptor `(w, rw, sgn)` evaluated at word `z`. -/
def apply6H4Basis (desc : Word4 × Word4 × Int) (z : Word4) : Int :=
  if desc.1 == desc.2.1 then h4Entry6 z desc.1
  else h4Entry6 z desc.1 + desc.2.2 * h4Entry6 z desc.2.1

/-- Exact Gram entry `108 * ⟨e_i, (H₄² - (4/9) H₄) e_j⟩ = 3 ⟨6H₄ e_i, 6H₄ e_j⟩ - 8 ⟨e_i, 6H₄ e_j⟩`. -/
def gram108 (di dj : Word4 × Word4 × Int) : Int :=
  let ipH := sumWord4 fun z =>
    let vi := apply6H4Basis di z
    if vi == 0 then 0 else vi * apply6H4Basis dj z
  let ipE :=
    if di.1 == di.2.1 then apply6H4Basis dj di.1
    else apply6H4Basis dj di.1 + di.2.2 * apply6H4Basis dj di.2.1
  3 * ipH - 8 * ipE

/-- Residual entry `(K² * S - B * Bᵀ)_{ij}`. -/
def residEntry (n : Nat) (K : Int) (S B : List (List Int)) (i j : Nat) : Int :=
  let bb := (List.range n).foldl (fun acc k => acc + get2 B i k * get2 B j k) 0
  K * K * get2 S i j - bb

/-- Check that `R = K² * S - B * Bᵀ` is symmetric and diagonally dominant on `0..n-1`. -/
def checkDiagDom (n : Nat) (K : Int) (S B : List (List Int)) : Bool :=
  (List.range n).all fun i =>
    let diag := residEntry n K S B i i
    let off := (List.range n).foldl (fun acc j =>
      if i == j then acc else acc + ((residEntry n K S B i j).natAbs : Int)) 0
    decide (off ≤ diag)

/-- Check that `M * v = 0` on `0..n-1` and `v[0] = 1`. -/
def checkNullVec (n : Nat) (M : List (List Int)) (v : List Int) : Bool :=
  (get1 v 0 == 1) &&
  (List.range n).all fun i =>
    ((List.range n).foldl (fun acc j => acc + get2 M i j * get1 v j) 0) == 0

/-- Check that `M` matches `gram108` on `basis` and is symmetric. -/
def checkGram (n : Nat) (basis : List (Word4 × Word4 × Int)) (M : List (List Int)) : Bool :=
  let d0 : Word4 × Word4 × Int := ((0, 0, 0, 0), (0, 0, 0, 0), 1)
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      (get2 M i j == gram108 (basis.getD i d0) (basis.getD j d0)) && (get2 M i j == get2 M j i)

/-- Check that `S` equals the principal submatrix `M[1.., 1..]` and is symmetric. -/
def checkSub (n : Nat) (M S : List (List Int)) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      (get2 S i j == get2 M (i + 1) (j + 1)) && (get2 S i j == get2 S j i)

def basisAp : List (Word4 × Word4 × Int) := [
  ((0, 0, 0, 0), (0, 0, 0, 0), (1 : Int)),
  ((0, 0, 1, 1), (1, 1, 0, 0), (1 : Int)),
  ((0, 0, 2, 2), (2, 2, 0, 0), (1 : Int)),
  ((0, 1, 0, 1), (1, 0, 1, 0), (1 : Int)),
  ((0, 1, 1, 0), (0, 1, 1, 0), (1 : Int)),
  ((0, 2, 0, 2), (2, 0, 2, 0), (1 : Int)),
  ((0, 2, 2, 0), (0, 2, 2, 0), (1 : Int)),
  ((1, 0, 0, 1), (1, 0, 0, 1), (1 : Int)),
  ((1, 1, 1, 1), (1, 1, 1, 1), (1 : Int)),
  ((1, 1, 2, 2), (2, 2, 1, 1), (1 : Int)),
  ((1, 2, 1, 2), (2, 1, 2, 1), (1 : Int)),
  ((1, 2, 2, 1), (1, 2, 2, 1), (1 : Int)),
  ((2, 0, 0, 2), (2, 0, 0, 2), (1 : Int)),
  ((2, 1, 1, 2), (2, 1, 1, 2), (1 : Int)),
  ((2, 2, 2, 2), (2, 2, 2, 2), (1 : Int))
]

def matAp : List (List Int) := [
  [408, -220, -220, -72, -104, -72, -104, 0, 24, 48, 0, 0, 0, 0, 24],
  [-220, 748, -160, 312, 78, -36, 24, 78, -220, -160, -36, 24, 0, 0, 48],
  [-220, -160, 748, -36, 24, 312, 78, 0, 48, -160, -36, 0, 78, 24, -220],
  [-72, 312, -36, 612, 294, 0, -36, 294, -72, -36, 0, -36, 0, 0, 0],
  [-104, 78, 24, 294, 298, -36, -92, 54, 0, 0, 0, 0, 0, 0, 0],
  [-72, -36, 312, 0, -36, 612, 294, 0, 0, -36, 0, 0, 294, -36, -72],
  [-104, 24, 78, -36, -92, 294, 298, 0, 0, 0, 0, 0, 54, 0, 0],
  [0, 78, 0, 294, 54, 0, 0, 298, -104, 24, -36, -92, 0, 0, 0],
  [24, -220, 48, -72, 0, 0, 0, -104, 408, -220, -72, -104, 0, 0, 24],
  [48, -160, -160, -36, 0, -36, 0, 24, -220, 748, 312, 78, 24, 78, -220],
  [0, -36, -36, 0, 0, 0, 0, -36, -72, 312, 612, 294, -36, 294, -72],
  [0, 24, 0, -36, 0, 0, 0, -92, -104, 78, 294, 298, 0, 54, 0],
  [0, 0, 78, 0, 0, 294, 54, 0, 0, 24, -36, 0, 298, -92, -104],
  [0, 0, 24, 0, 0, -36, 0, 0, 0, 78, 294, 54, -92, 298, -104],
  [24, 48, -220, 0, 0, -72, 0, 0, 24, -220, -72, 0, -104, -104, 408]
]

def nullAp : List Int := [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1]

def spdAp : List (List Int) := [
  [748, -160, 312, 78, -36, 24, 78, -220, -160, -36, 24, 0, 0, 48],
  [-160, 748, -36, 24, 312, 78, 0, 48, -160, -36, 0, 78, 24, -220],
  [312, -36, 612, 294, 0, -36, 294, -72, -36, 0, -36, 0, 0, 0],
  [78, 24, 294, 298, -36, -92, 54, 0, 0, 0, 0, 0, 0, 0],
  [-36, 312, 0, -36, 612, 294, 0, 0, -36, 0, 0, 294, -36, -72],
  [24, 78, -36, -92, 294, 298, 0, 0, 0, 0, 0, 54, 0, 0],
  [78, 0, 294, 54, 0, 0, 298, -104, 24, -36, -92, 0, 0, 0],
  [-220, 48, -72, 0, 0, 0, -104, 408, -220, -72, -104, 0, 0, 24],
  [-160, -160, -36, 0, -36, 0, 24, -220, 748, 312, 78, 24, 78, -220],
  [-36, -36, 0, 0, 0, 0, -36, -72, 312, 612, 294, -36, 294, -72],
  [24, 0, -36, 0, 0, 0, -92, -104, 78, 294, 298, 0, 54, 0],
  [0, 78, 0, 0, 294, 54, 0, 0, 24, -36, 0, 298, -92, -104],
  [0, 24, 0, 0, -36, 0, 0, 0, 78, 294, 54, -92, 298, -104],
  [48, -220, 0, 0, -72, 0, 0, 24, -220, -72, 0, -104, -104, 408]
]

def scaleAp : Int := 2048

def cholAp : List (List Int) := [
  [56008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11982, 54712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [23365, 2357, 44889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5841, 3119, 24266, 24835, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2696, 23328, 178, -8550, 44067, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1797, 6373, -4634, -12233, 22364, 23116, 0, 0, 0, 0, 0, 0, 0, 0],
  [5841, 1279, 24363, -16220, -3565, -1057, 18527, 0, 0, 0, 0, 0, 0, 0],
  [-16475, 72, 1844, 2064, -653, 3355, -18907, 32598, 0, 0, 0, 0, 0, 0],
  [-11982, -14890, 3655, 1117, 3925, 2563, 7313, -30552, 41811, 0, 0, 0, 0, 0],
  [-2696, -3350, 1579, -488, 1508, -267, -9298, -16013, 19008, 42881, 0, 0, 0, 0],
  [1797, 394, -4320, 3749, 646, 244, -12320, -19625, -3504, 20634, 15424, 0, 0, 0],
  [0, 5980, -314, -444, 24733, -16077, 3453, 4186, 5695, -4230, 14122, 8003, 0, 0],
  [0, 1840, -97, -137, -4427, 3684, -761, -899, 8158, 24964, -18526, 12357, 5083, 0],
  [3595, -16078, -1027, 2177, 2305, 2870, 3840, 6839, -22801, 5420, -1629, -27040, -8473, 1922]
]

theorem gramAp_ok : checkGram 15 basisAp matAp = true := by decide

theorem nullAp_ok : checkNullVec 15 matAp nullAp = true := by decide

theorem subAp_ok : checkSub 14 matAp spdAp = true := by decide

theorem certAp_ok : checkDiagDom 14 scaleAp spdAp cholAp = true := by decide

def basisAm : List (Word4 × Word4 × Int) := [
  ((0, 0, 1, 1), (1, 1, 0, 0), (-1 : Int)),
  ((0, 0, 2, 2), (2, 2, 0, 0), (-1 : Int)),
  ((0, 1, 0, 1), (1, 0, 1, 0), (-1 : Int)),
  ((0, 2, 0, 2), (2, 0, 2, 0), (-1 : Int)),
  ((1, 1, 2, 2), (2, 2, 1, 1), (-1 : Int)),
  ((1, 2, 1, 2), (2, 1, 2, 1), (-1 : Int))
]

def matAm : List (List Int) := [
  [652, -256, 312, -36, 256, 36],
  [-256, 652, -36, 312, -256, -36],
  [312, -36, 396, 0, 36, 0],
  [-36, 312, 0, 396, -36, 0],
  [256, -256, 36, -36, 652, 312],
  [36, -36, 0, 0, 312, 396]
]

def spdAm : List (List Int) := matAm

def scaleAm : Int := 16

def cholAm : List (List Int) := [
  [407, 0, 0, 0, 0, 0],
  [-161, 374, 0, 0, 0, 0],
  [196, 60, 241, 0, 0, 0],
  [-23, 204, -32, 239, 0, 0],
  [161, -106, -67, 58, 347, 0],
  [23, -15, -15, 13, 210, 234]
]

theorem gramAm_ok : checkGram 6 basisAm matAm = true := by decide

theorem certAm_ok : checkDiagDom 6 scaleAm spdAm cholAm = true := by decide

def basisBp : List (Word4 × Word4 × Int) := [
  ((0, 0, 1, 2), (2, 1, 0, 0), (1 : Int)),
  ((0, 0, 2, 1), (1, 2, 0, 0), (1 : Int)),
  ((0, 1, 0, 2), (2, 0, 1, 0), (1 : Int)),
  ((0, 1, 2, 0), (0, 2, 1, 0), (1 : Int)),
  ((0, 2, 0, 1), (1, 0, 2, 0), (1 : Int)),
  ((1, 0, 0, 2), (2, 0, 0, 1), (1 : Int)),
  ((1, 1, 1, 2), (2, 1, 1, 1), (1 : Int)),
  ((1, 1, 2, 1), (1, 2, 1, 1), (1 : Int)),
  ((1, 2, 2, 2), (2, 2, 2, 1), (1 : Int)),
  ((2, 1, 2, 2), (2, 2, 1, 2), (1 : Int))
]

def matBp : List (List Int) := [
  [596, 312, 294, 54, 54, 78, -196, -72, -48, -220],
  [312, 596, 54, 54, 294, 78, -48, -220, -196, -72],
  [294, 54, 504, 330, 108, 294, -72, 0, -36, -36],
  [54, 54, 330, 780, 330, 108, 0, 0, 0, 0],
  [54, 294, 108, 330, 504, 294, -36, -36, -72, 0],
  [78, 78, 294, 108, 294, 596, -196, -12, -196, -12],
  [-196, -48, -72, 0, -36, -196, 700, 408, -280, -268],
  [-72, -220, 0, 0, -36, -12, 408, 908, -268, -72],
  [-48, -196, -36, 0, -72, -196, -280, -268, 700, 408],
  [-220, -72, -36, 0, 0, -12, -268, -72, 408, 908]
]

def spdBp : List (List Int) := matBp

def scaleBp : Int := 512

def cholBp : List (List Int) := [
  [12497, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6544, 10647, 0, 0, 0, 0, 0, 0, 0, 0],
  [6167, -2461, 9380, 0, 0, 0, 0, 0, 0, 0],
  [1133, 633, 8644, 11314, 0, 0, 0, 0, 0, 0],
  [1133, 6543, 3990, 4118, 7423, 0, 0, 0, 0, 0],
  [1636, 915, 7381, -3352, 7218, 5904, 0, 0, 0, 0],
  [-4111, 1345, 1044, -461, -2135, -6728, 10659, 0, 0, 0],
  [-1510, -4488, -185, 544, 2713, -2196, 9217, 10866, 0, 0],
  [-1007, -4207, -1448, 1443, 1297, -6728, -10527, -1194, 1165, 0],
  [-4615, 1064, 2307, -1360, -719, -2196, -10321, 6659, -2108, 6909]
]

theorem gramBp_ok : checkGram 10 basisBp matBp = true := by decide

theorem certBp_ok : checkDiagDom 10 scaleBp spdBp cholBp = true := by decide

def basisBm : List (Word4 × Word4 × Int) := [
  ((0, 0, 1, 2), (2, 1, 0, 0), (-1 : Int)),
  ((0, 0, 2, 1), (1, 2, 0, 0), (-1 : Int)),
  ((0, 1, 0, 2), (2, 0, 1, 0), (-1 : Int)),
  ((0, 1, 2, 0), (0, 2, 1, 0), (-1 : Int)),
  ((0, 2, 0, 1), (1, 0, 2, 0), (-1 : Int)),
  ((1, 0, 0, 2), (2, 0, 0, 1), (-1 : Int)),
  ((1, 1, 1, 2), (2, 1, 1, 1), (-1 : Int)),
  ((1, 1, 2, 1), (1, 2, 1, 1), (-1 : Int)),
  ((1, 2, 2, 2), (2, 2, 2, 1), (-1 : Int)),
  ((2, 1, 2, 2), (2, 2, 1, 2), (-1 : Int))
]

def matBm : List (List Int) := [
  [596, 312, 294, 54, 54, 78, -196, -72, 96, 148],
  [312, 596, 54, -54, 294, -78, -96, -148, 196, 72],
  [294, 54, 504, 222, -108, 294, -72, 0, -36, 36],
  [54, -54, 222, 228, -222, 108, 0, 0, 0, 0],
  [54, 294, -108, -222, 504, -294, 36, -36, 72, 0],
  [78, -78, 294, 108, -294, 596, -196, -60, -196, -60],
  [-196, -96, -72, 0, 36, -196, 700, 252, -136, 124],
  [-72, -148, 0, 0, -36, -60, 252, 284, 124, 72],
  [96, 196, -36, 0, 72, -196, -136, 124, 700, 252],
  [148, 72, 36, 0, 0, -60, 124, 72, 252, 284]
]

def nullBm : List Int := [1, -1, -1, 1, 1, 1, 1, -1, 1, -1]

def spdBm : List (List Int) := [
  [596, 54, -54, 294, -78, -96, -148, 196, 72],
  [54, 504, 222, -108, 294, -72, 0, -36, 36],
  [-54, 222, 228, -222, 108, 0, 0, 0, 0],
  [294, -108, -222, 504, -294, 36, -36, 72, 0],
  [-78, 294, 108, -294, 596, -196, -60, -196, -60],
  [-96, -72, 0, 36, -196, 700, 252, -136, 124],
  [-148, 0, 0, -36, -60, 252, 284, 124, 72],
  [196, -36, 0, 72, -196, -136, 124, 700, 252],
  [72, 36, 0, 0, -60, 124, 72, 252, 284]
]

def scaleBm : Int := 32

def cholBm : List (List Int) := [
  [780, 0, 0, 0, 0, 0, 0, 0, 0],
  [71, 713, 0, 0, 0, 0, 0, 0, 0],
  [-71, 326, 347, 0, 0, 0, 0, 0, 0],
  [386, -193, -395, 414, 0, 0, 0, 0, 0],
  [-102, 432, -108, -532, 341, 0, 0, 0, 0],
  [-126, -91, 59, 221, -148, 785, 0, 0, 0],
  [-194, 19, -58, 46, -210, 252, 371, 0, 0],
  [257, -77, 125, 21, -341, -225, 457, 501, 0],
  [95, 42, -20, -88, -349, 142, -40, 345, 86]
]

theorem gramBm_ok : checkGram 10 basisBm matBm = true := by decide

theorem nullBm_ok : checkNullVec 10 matBm nullBm = true := by decide

theorem subBm_ok : checkSub 9 matBm spdBm = true := by decide

theorem certBm_ok : checkDiagDom 9 scaleBm spdBm cholBm = true := by decide

end MassGapLocality.AKLTCert
