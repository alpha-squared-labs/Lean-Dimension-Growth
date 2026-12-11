/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptLocallyClosed
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.BinaryRatioPolynomialCoordinates

/-! Boundedness of the entire original four-coordinate determinant ratio
phase in the six-variable regular-pencil count, on both of its curves. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

private theorem chartBound {K : Type} [Field K] {n b : ℕ} (D : Poly K n) (R : List (Poly K n))
    (S : Set (Vec K n)) (arity : n ≤ b) (count : R.length + 1 ≤ b)
    (degD : D.totalDegree ≤ b) (degree : ∀ f ∈ R, f.totalDegree ≤ b)
    (mem : ∀ x, x ∈ S ↔ eval x D ≠ 0 ∧ ∀ p ∈ R, eval x p = 0) : complexity S b := by
  let U : Chart K n := ⟨R,[D]⟩
  have bd : U.bounded b := ⟨count,fun f hf ↦ by
    rcases List.mem_append.mp hf with h | h
    · exact degree f h
    · obtain rfl := List.mem_singleton.mp h
      exact degD⟩
  have eq : S = U.carrier := by ext x; rw [mem]; simp [U,Chart.carrier,and_comm]
  rw [eq]
  exact ⟨arity,[U],by simpa using (show 1 ≤ b by omega),by simpa,by simp⟩

private theorem fractionOnChart {K : Type} [Field K] {n : ℕ} (D E Q N : Poly K n) (W : Set (Vec K n)) (f : Vec K n → K)
    (mask : ∀ x, x ∈ W ↔ eval x D ≠ 0 ∧ eval x E = 0)
    (unit : ∀ x ∈ W, eval x Q ≠ 0) (rep : ∀ x ∈ W, f x * eval x Q = eval x N)
    {b : ℕ} (arity : n+1 ≤ b) (three : 3 ≤ b) (degD : D.totalDegree ≤ b) (degE : E.totalDegree ≤ b)
    (degQ : 1 + Q.totalDegree ≤ b) (degN : N.totalDegree ≤ b) : complexity (functionGraph W f) b := by
  let J := rename (Fin.castAdd 1 : Fin n → Fin (n+1)) (R:=K)
  let T := X (Fin.last n) * J Q - J N
  apply chartBound (J D) [J E,T] _ arity three ((totalDegree_rename_le ..).trans degD)
  · intro f mem
    rcases (show f = J E ∨ f = T by simpa using mem) with rfl | rfl
    · exact (totalDegree_rename_le ..).trans degE
    · exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans
        ((Nat.add_le_add (totalDegree_X _).le (totalDegree_rename_le ..)).trans degQ))
        ((totalDegree_rename_le ..).trans degN))
  intro z
  let x := front (n:=1) z
  have v (F : Poly K n) : eval z (J F) = eval x F := eval_rename ..
  change (x ∈ W ∧ z (Fin.last n) = f x) ↔ _
  have vt : eval z T = z (Fin.last n) * eval x Q - eval x N := by
    change eval z (X (Fin.last n) * J Q - J N) = _
    rw [map_sub,map_mul,eval_X,v,v]
  simp only [v,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,vt,sub_eq_zero]
  constructor
  · rintro ⟨mem,e⟩
    exact ⟨(mask x).mp mem |>.1,(mask x).mp mem |>.2,e ▸ rep x mem⟩
  · rintro ⟨d,e,q⟩
    have mem := (mask x).mpr ⟨d,e⟩
    exact ⟨mem,mul_right_cancel₀ (unit x mem) (q.trans (rep x mem).symm)⟩

private theorem boundedChartFraction_of_degrees {k : Type} [Field k] {n : ℕ} (A : Phase k 0 n)
    (D E N d : Poly (Alg k) n)
    (mask : ∀ x, x ∈ A.domain 0 ↔ eval x D ≠ 0 ∧ eval x E = 0)
    (unit : ∀ x ∈ A.domain 0, A.unit 0 x = eval x d)
    (nz : ∀ x ∈ A.domain 0, A.unit 0 x ≠ 0)
    (rep : ∀ x ∈ A.domain 0, A.value 0 x * eval x D = eval x N)
    {b : ℕ} (arity : n+1 ≤ b) (three : 3 ≤ b) (degD : 1 + D.totalDegree ≤ b)
    (degE : E.totalDegree ≤ b) (degN : N.totalDegree ≤ b) (degd : d.totalDegree ≤ b) : A.bounded b := by
  let W := A.domain 0
  let extend (f : Vec (Alg k) n → Alg k) := fun x : Vec (Alg k) (0+n) ↦ f (back (m:=0) x)
  let W' := {x : Vec (Alg k) (0+n) | back (m:=0) x ∈ W}
  let h : Fin n → Fin (0+n) := Fin.natAdd 0
  let D' := rename h D
  let E' := rename h E
  let N' := rename h N
  let d' := rename h d
  have ev (x : Vec (Alg k) (0+n)) (F : Poly (Alg k) n) : eval x (rename h F) = eval (back (m:=0) x) F := eval_rename ..
  have mask' (x) : x ∈ W' ↔ eval x D' ≠ 0 ∧ eval x E' = 0 := by
    change back (m:=0) x ∈ W ↔ _
    simpa only [D',E',ev] using mask (back x)
  have den' (x) (hx : x ∈ W') := ((mask' x).mp hx).1
  have rep' (x) (hx : x ∈ W') : extend (A.value 0) x * eval x D' = eval x N' := by
    simpa only [extend,D',N',ev] using rep (back x) hx
  have unit' (x) (hx : x ∈ W') : extend (A.unit 0) x = eval x d' := by
    simpa only [extend,d',ev] using unit (back x) hx
  have hD : 1 + D'.totalDegree ≤ b := (Nat.add_le_add_left (totalDegree_rename_le ..) 1).trans degD
  have hE : E'.totalDegree ≤ b := (totalDegree_rename_le ..).trans degE
  have a₀ := chartBound D' [E'] W' (by omega : 0+n ≤ b) (by simpa using (show 2 ≤ b by omega))
    (by omega) (by simpa using hE) (fun x ↦ by simpa using mask' x)
  have a₁ := fractionOnChart D' E' D' N' W' (extend (A.value 0)) mask' den' rep' (by simpa using arity)
    three (by omega) hE hD ((totalDegree_rename_le ..).trans degN)
  have a₂ := fractionOnChart D' E' 1 d' W' (extend (A.unit 0)) mask' (by simp) (by simpa using unit')
    (by simpa using arity) three (by omega) hE (by simp; omega) ((totalDegree_rename_le ..).trans degd)
  have joint' : joint A.domain = W' := by
    ext x
    change back x ∈ A.domain (front x) ↔ back x ∈ A.domain 0
    rw [Subsingleton.elim (front x : Vec (Alg k) 0) 0]
  have unpack (f : Vec (Alg k) 0 → Vec (Alg k) n → Alg k) :
      (fun x : Vec (Alg k) (0+n) ↦ f (front x) (back x)) = extend (f 0) := by
    funext x
    rw [Subsingleton.elim (front x : Vec (Alg k) 0) 0]
  change complexity (joint A.domain) _ ∧ complexity (functionGraph _ (fun x ↦ A.value (front x) (back x))) _ ∧
    complexity (functionGraph _ (fun x ↦ A.unit (front x) (back x))) _ ∧
    regOn (joint A.domain) (fun x ↦ A.value (front x) (back x)) ∧
    regOn (joint A.domain) (fun x ↦ A.unit (front x) (back x)) ∧
    ∀ x ∈ joint A.domain, (fun y ↦ A.unit (front y) (back y)) x ≠ 0
  rw [joint',unpack A.value,unpack A.unit]
  refine ⟨a₀,a₁,a₂,?_,?_,?_⟩
  · exact fun x hx ↦ ⟨N',D',den' x hx,fun y hy _ ↦ rep' y hy⟩
  · exact fun x _ ↦ ⟨d',1,by simp,fun y hy _ ↦ by simpa using unit' y hy⟩
  · exact fun x hx ↦ nz (back x) hx

private theorem boundedChartFraction {k : Type} [Field k] {n : ℕ} (A : Phase k 0 n)
    (D E N d : Poly (Alg k) n)
    (mask : ∀ x, x ∈ A.domain 0 ↔ eval x D ≠ 0 ∧ eval x E = 0)
    (unit : ∀ x ∈ A.domain 0, A.unit 0 x = eval x d)
    (nz : ∀ x ∈ A.domain 0, A.unit 0 x ≠ 0)
    (rep : ∀ x ∈ A.domain 0, A.value 0 x * eval x D = eval x N) :
    ∃ b, A.bounded b := by
  let b := n+4+D.totalDegree+E.totalDegree+N.totalDegree+d.totalDegree
  exact ⟨b,boundedChartFraction_of_degrees A D E N d mask unit nz rep
    (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
    (by dsimp [b]; omega) (by dsimp [b]; omega)⟩

private theorem clearRatio {K : Type} [Field K] (c : Bool) (U κ r t y z d n : K)
    (unit : z ≠ 0) (eq : d*y = n) :
    ((if c then t else U/z)*y - κ*r) * (z*d) =
      (if c then t*z else U)*n - κ*r*(z*d) := by
  rw [←eq]
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte]
  · field_simp [unit]
  · ring

variable {k : Type} [Field k] (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (U κ : Alg k) (c : Bool)
local notation "Ω" => Alg k
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c

/-- The entire ratio fibre is bounded, including the two phase graphs and
regularity at every original point. -/
theorem determinantRatio_bounded_twelve : (orig).bounded 12 := by
  let W := (orig).domain 0
  let v := (orig).value 0
  let u := (orig).unit 0
  let j := rename (Fin.castAdd 2 : Fin 2 → Fin 4) (R:=Ω)
  let d := j (pencilPolynomial P).det
  let n := j (pencilNumerator P ν l)
  let s := (X (2:Fin 4) * (1-X 2) : Poly Ω 4)
  let D := s*d
  let E : Poly Ω 4 := if c then C U * X 3 ^ 2 - s else X 3
  let T : Poly Ω 4 := if c then X 3*s else C U
  let N := T*n - C κ*X 2*D
  have jd (x : Vec Ω 4) : eval x d = eval (front (m:=2) (n:=2) x) (pencilPolynomial P).det := eval_rename (Fin.castAdd 2 : Fin 2 → Fin 4) x _
  have jn (x : Vec Ω 4) : eval x n = eval (front (m:=2) (n:=2) x) (pencilNumerator P ν l) := eval_rename (Fin.castAdd 2 : Fin 2 → Fin 4) x _
  have sv (x : Vec Ω 4) : eval x s = x 2*(1-x 2) := by simp [s]
  have mask (x : Vec Ω 4) : x ∈ W ↔ eval x D ≠ 0 ∧ eval x E = 0 := by
    change (x 2*(1-x 2)≠0 ∧ (if c then U*(x 3)^2 = x 2*(1-x 2) else x 3=0) ∧ eval (front (m:=2) (n:=2) x) (pencilPolynomial P).det ≠ 0) ↔ _
    cases c <;> simp only [D,E,Bool.false_eq_true,↓reduceIte,map_mul,map_sub,eval_C,eval_X,map_pow,sv,jd,mul_ne_zero_iff,sub_eq_zero] <;> tauto
  have uu (x : Vec Ω 4) : u x = eval x d := (jd x).symm
  have rep (x : Vec Ω 4) (hx : x ∈ W) : v x * eval x D = eval x N := by
    have delta : x 2*(1-x 2)≠0 := hx.1
    have hd : eval (front (m:=2) (n:=2) x) (pencilPolynomial P).det ≠ 0 := hx.2.2
    have pn : eval (front (m:=2) (n:=2) x) (pencilPolynomial P).det * pencilPhase P ν l (front (m:=2) (n:=2) x) = eval (front (m:=2) (n:=2) x) (pencilNumerator P ν l) :=
      ((determinantPencil_originalGraph (k:=k) P ν l).2.2 (front (m:=2) (n:=2) x) hd _).mp rfl
    change ((if c then x 3 else U/(x 2*(1-x 2))) * pencilPhase P ν l (front (m:=2) (n:=2) x) - κ*x 2) * _ = _
    have vt : eval x T = (if c then x 3 * (x 2*(1-x 2)) else U) := by
      cases c <;> simp only [T,Bool.false_eq_true,↓reduceIte,map_mul,eval_X,eval_C,sv]
    simp only [N,D,map_sub,map_mul,eval_C,eval_X,vt,sv,jd,jn]
    exact clearRatio c U κ _ _ _ _ _ _ delta pn
  obtain ⟨hd,hn,_⟩ := determinantPencil_originalGraph (k:=k) P ν l
  have dd : d.totalDegree ≤ 6 := (totalDegree_rename_le ..).trans hd
  have dn : n.totalDegree ≤ 9 := (totalDegree_rename_le ..).trans hn
  have xs (i : Fin 4) : (X i : Poly Ω 4).totalDegree ≤ 1 := (totalDegree_X _).le
  have ds : s.totalDegree ≤ 2 := (totalDegree_mul ..).trans
    (Nat.add_le_add (xs 2) ((totalDegree_sub ..).trans (max_le (by simp) (xs 2))))
  have dD : D.totalDegree ≤ 8 := (totalDegree_mul ..).trans (Nat.add_le_add ds dd)
  have dE : E.totalDegree ≤ 2 := by
    cases c
    · exact (xs 3).trans (by decide)
    · exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by
        simpa only [totalDegree_C,zero_add] using (totalDegree_pow ..).trans
          (by have := xs 3; omega : 2 * (X (3:Fin 4) : Poly Ω 4).totalDegree ≤ 2))) ds)
  have dT : T.totalDegree ≤ 3 := by
    cases c
    · simp [T]
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (xs 3) ds)
  have dN : N.totalDegree ≤ 12 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add dT dn)) ((totalDegree_mul ..).trans
      ((Nat.add_le_add ((totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using xs 2)) dD).trans (by decide))))
  exact boundedChartFraction_of_degrees (orig) D E N d mask (fun x _ ↦ uu x) (fun x hx ↦ hx.2.2) rep
    (by decide) (by decide) (by omega) (by omega) dN (by omega)

/-- The original existential boundedness interface. -/
theorem determinantRatio_bounded : ∃ b, (orig).bounded b := ⟨12,determinantRatio_bounded_twelve P ν l U κ c⟩

end DimensionGrowth.RatioLeray
