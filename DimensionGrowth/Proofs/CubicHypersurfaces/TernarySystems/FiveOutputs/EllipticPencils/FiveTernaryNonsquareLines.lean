/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Tactic

/-! Lines on the two base-point-free projections of the ternary
Veronese surface. The projection centre has rank two for κ = 0
and rank three for κ ≠ 0. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def ternaryNonsquareCentreMap {R : Type*} [CommRing R] (κ : R) (x : Vec R 3) : Vec R 5 :=
  ![x 0^2, x 1^2, x 0*x 2, x 1*x 2, x 2^2-κ*x 0*x 1]

variable {k : Type} [Field k]

private def centreEquations (κ : k) (y : Vec k 5) : Prop :=
  (y 2^2-y 0*y 4)^2 = κ^2*y 0^3*y 1 ∧
  (y 3^2-y 1*y 4)^2 = κ^2*y 1^3*y 0 ∧ y 0*y 3^2 = y 1*y 2^2

private theorem centreEquations_of_closedImage (M : NormalForms k 3 5) (κ : k)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x, T (M.mapValue x) = ternaryNonsquareCentreMap κ (S x))
    (y₀ : Vec k 5) (mem : y₀ ∈ zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) :
    centreEquations κ (T y₀) := by
  let y := T y₀
  have van (P : Poly k 5) (h : ∀ x, eval (ternaryNonsquareCentreMap κ x) P=0) :
      eval y P=0 := by
    refine (eval_linearPullback T.toLinearMap y₀ P).symm.trans ?_
    apply mem
    rintro _ ⟨x,rfl⟩
    change eval (M.mapValue x) (linearPullback T.toLinearMap P)=0
    rw [eval_linearPullback]
    change eval (T (M.mapValue x)) P=0
    rw [model]
    exact h (S x)
  have quartic (i j a : Fin 5) (h : ∀ x : Vec k 3,
      let v := ternaryNonsquareCentreMap κ x
      (v a^2-v i*v 4)^2=κ^2*v i^3*v j) : (y a^2-y i*y 4)^2=κ^2*y i^3*y j := by
    let P : Poly k 5 := (X a^2-X i*X 4)^2-C κ^2*X i^3*X j
    have zero := van P (fun x ↦ by simpa [P,sub_eq_zero] using h x)
    simpa [P,sub_eq_zero] using zero
  refine ⟨quartic 0 1 2 (fun x ↦ by dsimp [ternaryNonsquareCentreMap]; ring),
    quartic 1 0 3 (fun x ↦ by dsimp [ternaryNonsquareCentreMap]; ring), ?_⟩
  have zero := van ((X 0*X 3^2-X 1*X 2^2 : Poly k 5)) (fun x ↦ by simp [ternaryNonsquareCentreMap]; ring)
  simpa [sub_eq_zero] using zero

private def swapOutputs (y : Vec k 5) : Vec k 5 := ![y 1,y 0,y 3,y 2,y 4]

private theorem swapEquations (κ : k) (y : Vec k 5) (eq : centreEquations κ y) :
    centreEquations κ (swapOutputs y) := ⟨eq.2.1,eq.1,eq.2.2.symm⟩

/-- With the first coordinate fixed on a line, its xz, yz and last
coordinates are fixed. Its y² coordinate is fixed unless both κ and
the original xz coordinate vanish. -/
private theorem chartDirection (κ : k) (two : (2:k)≠0) (y w : Vec k 5)
    (nonzero : y 0≠0) (normalize : w 0=0)
    (line : ∀ s t : k, centreEquations κ (s • w+t • y)) :
    w 2=0 ∧ w 3=0 ∧ w 4=0 ∧ ((κ≠0 ∨ y 2≠0) → w 1=0) := by
  have pure : centreEquations κ w := by simpa using line 1 0
  have base : centreEquations κ y := by simpa using line 0 1
  have plus := line 1 1
  have minus := line (-1) 1
  simp only [centreEquations,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,neg_one_mul,normalize,
    zero_add,neg_zero] at pure plus minus
  have w2 : w 2=0 := by
    have sq : (w 2^2)^2=0 := by simpa using pure.1
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp ((pow_eq_zero_iff (by decide : 2≠0)).mp sq)
  rw [w2] at plus minus pure
  have vanish : (2:k)*y 0^2*w 4^2=0 := by linear_combination plus.1+minus.1-2*base.1
  have w4 : w 4=0 := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero two (pow_ne_zero _ nonzero)) (pow_ne_zero _ ne) vanish
  rw [w4] at pure plus
  have w3 : w 3=0 := by
    have sq : (w 3^2)^2=0 := by simpa using pure.2.1
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp ((pow_eq_zero_iff (by decide : 2≠0)).mp sq)
  rw [w3] at plus
  refine ⟨w2,w3,w4,?_⟩
  rintro (nk|nc)
  · have vanish : κ^2*y 0^3*w 1=0 := by linear_combination base.1-plus.1
    exact (mul_eq_zero.mp vanish).resolve_left (mul_ne_zero (pow_ne_zero _ nk) (pow_ne_zero _ nonzero))
  · have vanish : y 2^2*w 1=0 := by linear_combination base.2.2-plus.2.2
    exact (mul_eq_zero.mp vanish).resolve_left (pow_ne_zero _ nc)

private theorem firstChart (κ : k) (two : (2:k)≠0) (y v : Vec k 5) (nonzero : y 0≠0)
    (line : ∀ s t : k, centreEquations κ (s • v+t • y)) :
    ∃ r : k, (κ≠0 ∨ y 2≠0 → v=r • y) ∧
      v 2=r*y 2 ∧ v 3=r*y 3 ∧ v 4=r*y 4 := by
  let r := v 0/y 0
  let w := v-r • y
  have w0 : w 0=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ nonzero).symm
  have normalized (s t : k) : s • w+t • y = s • v+(t-s*r) • y := by
    ext i
    simp only [w,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  obtain ⟨w2,w3,w4,w1⟩ := chartDirection κ two y w nonzero w0
    (fun s t ↦ normalized s t ▸ line s (t-s*r))
  refine ⟨r,fun cond ↦ ?_,sub_eq_zero.mp w2,sub_eq_zero.mp w3,sub_eq_zero.mp w4⟩
  apply sub_eq_zero.mp
  show w=0
  exact funext fun i ↦ by fin_cases i <;> first | exact w0 | exact w1 cond | exact w2 | exact w3 | exact w4

private def binaryOutputPlane (v : Vec k 5) : Prop := v 2=0 ∧ v 3=0 ∧ v 4=0

private theorem firstChart_cases (κ : k) (two : (2:k)≠0) (y v : Vec k 5) (nonzero : y 0≠0)
    (line : ∀ s t : k, centreEquations κ (s • v+t • y)) :
    (∃ r : k, v=r • y) ∨ (κ=0 ∧ binaryOutputPlane y ∧ binaryOutputPlane v) := by
  obtain ⟨r,prop,c,d,e⟩ := firstChart κ two y v nonzero line
  by_cases good : κ≠0 ∨ y 2≠0
  · exact Or.inl ⟨r,prop good⟩
  push Not at good
  have base : centreEquations κ y := by simpa using line 0 1
  have zero : (-(y 0*y 4))^2=0 := by simpa [good.1,good.2] using base.1
  have y4 := (mul_eq_zero.mp (neg_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zero))).resolve_left nonzero
  have zero : (y 3^2)^2=0 := by simpa [good.1,y4] using base.2.1
  have y3 := (pow_eq_zero_iff (by decide : 2≠0)).mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zero)
  exact Or.inr ⟨good.1,⟨good.2,y3,y4⟩,by simpa [good.2] using c,by simpa [y3] using d,by simpa [y4] using e⟩

private theorem binaryChart_cases (κ : k) (two : (2:k)≠0) (y v : Vec k 5) (chart : y 0≠0 ∨ y 1≠0)
    (line : ∀ s t : k, centreEquations κ (s • v+t • y)) :
    (∃ r : k, v=r • y) ∨ (κ=0 ∧ binaryOutputPlane y ∧ binaryOutputPlane v) := by
  rcases chart with a|b
  · exact firstChart_cases κ two y v a line
  have commute (s t : k) : swapOutputs (s • v+t • y)=s • swapOutputs v+t • swapOutputs y := by
    funext i; fin_cases i <;> rfl
  rcases firstChart_cases κ two (swapOutputs y) (swapOutputs v) b
      (fun s t ↦ commute s t ▸ swapEquations κ _ (line s t)) with ⟨r,eq⟩ | ⟨nk,h,w⟩
  · exact Or.inl ⟨r,funext fun i ↦ by
      fin_cases i
      · exact congrFun eq 1
      · exact congrFun eq 0
      · exact congrFun eq 3
      · exact congrFun eq 2
      · exact congrFun eq 4⟩
  exact Or.inr ⟨nk,⟨h.2.1,h.1,h.2.2⟩,w.2.1,w.1,w.2.2⟩

private theorem remainingAxis (κ : k) (y : Vec k 5) (a : y 0=0) (b : y 1=0)
    (eq : centreEquations κ y) : y 2=0 ∧ y 3=0 := by
  have sq (x : k) (h : (x^2)^2=0) : x=0 :=
    (pow_eq_zero_iff (by decide : 2≠0)).mp ((pow_eq_zero_iff (by decide : 2≠0)).mp h)
  exact ⟨sq _ (by simpa [a,b] using eq.1),sq _ (by simpa [a,b] using eq.2.1)⟩

private theorem closedPencil (κ : k) (two : (2:k)≠0) (y v : Vec k 5) (ny : y≠0)
    (line : ∀ s t : k, centreEquations κ (s • v+t • y)) :
    (∃ r : k, v=r • y) ∨ (κ=0 ∧ binaryOutputPlane y ∧ binaryOutputPlane v) := by
  by_cases hy : y 0≠0 ∨ y 1≠0
  · exact binaryChart_cases κ two y v hy line
  by_cases hv : v 0≠0 ∨ v 1≠0
  · rcases binaryChart_cases κ two v y hv (fun s t ↦ (add_comm (t • v) (s • y)) ▸ line t s) with ⟨r,eq⟩ | ⟨nk,h,w⟩
    · have nr : r≠0 := fun zr ↦ ny (by simpa [zr] using eq)
      exact Or.inl ⟨r⁻¹,by rw [eq,inv_smul_smul₀ nr]⟩
    exact Or.inr ⟨nk,w,h⟩
  push Not at hy hv
  obtain ⟨yc,yd⟩ := remainingAxis κ y hy.1 hy.2 (by simpa using line 0 1)
  obtain ⟨vc,vd⟩ := remainingAxis κ v hv.1 hv.2 (by simpa using line 1 0)
  have ye : y 4≠0 := fun zero ↦ ny (funext fun i ↦ by
    fin_cases i <;> first | exact hy.1 | exact hy.2 | exact yc | exact yd | exact zero)
  refine Or.inl ⟨v 4/y 4,funext fun i ↦ ?_⟩
  fin_cases i <;> simp [hy.1,hy.2,hv.1,hv.2,yc,yd,vc,vd,div_mul_cancel₀ _ ye]

/-- The rank-three projection contains no projective lines. For a rank-two
centre every projective line in the closed image lies in its projected
binary plane. The conclusion is given in the original output basis. -/
theorem fiveTernary_nonsquareCentre_outputPencil (M : NormalForms k 3 5) (κ : k) (two : (2:k)≠0)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x, T (M.mapValue x)=ternaryNonsquareCentreMap κ (S x))
    (y v : Vec k 5) (ny : y≠0)
    (line : ∀ s t : k, s • v+t • y∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) :
    (∃ r : k, v=r • y) ∨ (κ=0 ∧ (T y) 2=0 ∧ (T y) 3=0 ∧ (T y) 4=0 ∧
      (T v) 2=0 ∧ (T v) 3=0 ∧ (T v) 4=0) := by
  have laws (s t : k) := centreEquations_of_closedImage M κ S T model _ (line s t)
  rcases closedPencil κ two (T y) (T v) (T.map_ne_zero_iff.mpr ny)
      (fun s t ↦ by simpa only [map_add,map_smul] using laws s t) with ⟨r,eq⟩ | ⟨nk,a,b⟩
  · exact Or.inl ⟨r,T.injective (eq.trans (T.map_smul r y).symm)⟩
  exact Or.inr ⟨nk,a.1,a.2.1,a.2.2,b⟩

/-- Every point of the unique projective line for a rank-two projection
is actually attained. -/
theorem fiveTernary_rankTwoCentre_lineInImage [IsAlgClosed k] (M : NormalForms k 3 5)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x, T (M.mapValue x)=ternaryNonsquareCentreMap 0 (S x))
    (v : Vec k 5) (c : (T v) 2=0) (d : (T v) 3=0) (e : (T v) 4=0) : v∈Set.range M.mapValue := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((T v) 0) (by decide : 0<2)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((T v) 1) (by decide : 0<2)
  refine ⟨S.symm ![u,w,0],T.injective ?_⟩
  rw [model,S.apply_symm_apply]
  ext i
  fin_cases i <;> simp [ternaryNonsquareCentreMap,hu,hw,c,d,e]

/-- For nonzero displacement the binary projection is the only
additional two-dimensional stratum beyond proportional outputs. -/
theorem fiveTernary_nonsquareCentre_alignment [IsAlgClosed k] (M : NormalForms k 3 5)
    (κ : k) (two : (2:k)≠0) (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x, T (M.mapValue x)=ternaryNonsquareCentreMap κ (S x))
    (p : Vec k 3) (v : Vec k 5) (np : p≠0) (dim : 2≤affineDim (twoEndpointFiber M p v)) :
    (∃ r : k, v=r • M.mapValue p) ∨ (κ=0 ∧ (S p) 2=0 ∧ (T v) 2=0 ∧ (T v) 3=0 ∧ (T v) 4=0) := by
  have ny : M.mapValue p≠0 := by
    intro zero
    have h := model p
    rw [zero,map_zero] at h
    have a : S p 0=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp (congrFun h.symm 0)
    have b : S p 1=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp (congrFun h.symm 1)
    have e : S p 2^2=0 := by simpa [ternaryNonsquareCentreMap,a,b] using congrFun h.symm 4
    apply np (S.map_eq_zero_iff.mp (funext fun i ↦ ?_))
    fin_cases i <;> first | exact a | exact b | exact (pow_eq_zero_iff (by decide : 2≠0)).mp e
  rcases fiveTernary_nonsquareCentre_outputPencil M κ two S T model _ _ ny
      (fiveTernary_twoEndpoint_outputLine M (by decide) p v dim) with prop | ⟨nk,_,_,e,c,d,h⟩
  · exact Or.inl prop
  have zero : S p 2^2=0 := by simpa [model,ternaryNonsquareCentreMap,nk] using e
  exact Or.inr ⟨nk,(pow_eq_zero_iff (by decide : 2≠0)).mp zero,c,d,h⟩

end DimensionGrowth
