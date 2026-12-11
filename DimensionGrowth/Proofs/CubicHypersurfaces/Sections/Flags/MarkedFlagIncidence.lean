/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceFlagIncidence
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.MarkedCubicSections
import Mathlib.Algebra.MvPolynomial.Funext

/-! Integral surface frames in the two incidences of the short-section counts for cubic fivefolds
and sixfolds: the surface contains a prescribed line, or contains a plane in a prescribed
three-space. Smoothness is required at the marked point of the indicated ambient cubic section. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def markedIntegralSection (F : Poly K n) (V : Submodule K (Vec K n)) (x : Vec K n) (s : ℕ) : Prop :=
  ∃ (L : Vec K s →ₗ[K] Vec K n) (u : Vec K s), Function.Injective L ∧ LinearMap.range L = V ∧
    L u = x ∧ geoForm 3 (linearPullback L F) ∧ eval u (linearPullback L F) = 0 ∧
    gradientAt (linearPullback L F) u ≠ 0

private theorem composedPullback {a b : ℕ} (L : Vec K a →ₗ[K] Vec K n) (J : Vec K b →ₗ[K] Vec K a)
    (F : Poly K n) : linearPullback (L.comp J) F = linearPullback J (linearPullback L F) :=
  MvPolynomial.funext fun x ↦ by simp only [eval_linearPullback,LinearMap.comp_apply]

omit [CharZero K] in
private theorem containsPair_of_rankTwo (V : Submodule K (Vec K n)) (rank : finrank K V = 2)
    {x : Vec K n} (hx : x ∈ V) (nz : x ≠ 0) :
    ∃ y ∈ V, ∀ W : Submodule K (Vec K n), x ∈ W → y ∈ W → V ≤ W := by
  obtain ⟨y,hy,out⟩ : ∃ y ∈ V, y ∉ K ∙ x := by
    by_contra! le
    have h := Submodule.finrank_mono (show V ≤ K ∙ x from le)
    rw [rank,finrank_span_singleton nz] at h; omega
  have ind : LinearIndependent K ![x,y] := (LinearIndependent.pair_iff' nz).mpr
    (fun c h ↦ out (h ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)))
  have sub (W : Submodule K (Vec K n)) (p : x ∈ W) (q : y ∈ W) :
      Submodule.span K (Set.range ![x,y]) ≤ W := by
    apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption
  have span := Submodule.eq_of_le_of_finrank_eq (sub V hx hy)
    ((finrank_span_eq_card ind).trans ((Fintype.card_fin 2).trans rank.symm))
  exact ⟨y,hy,fun W p q ↦ span ▸ sub W p q⟩

/-- Every rational line through a regular marked point in the given
ambient section lies on a rational three-space with integral cubic. -/
theorem markedFlag_lineIncidence {F : Poly K n} {V T : Submodule K (Vec K n)} {x : Vec K n}
    {s : ℕ} (ambient : markedIntegralSection F V x (s+1)) (hs : 4 ≤ s+1)
    (rank : finrank K T = 2) (sub : T ≤ V) (through : x ∈ T) (nz : x ≠ 0) :
    ∃ U, integralCubicFrameOn F U ∧ T ≤ U ∧ U ≤ V := by
  obtain ⟨L,u,inj,rfl,mark,geo,on,regular⟩ := ambient
  obtain ⟨y,hy,contains⟩ := containsPair_of_rankTwo T rank through nz
  obtain ⟨v,hv⟩ := sub hy
  obtain ⟨J,ji,xj,yj,surface⟩ := smoothPoint_lineIntegralSurface K s hs geo u v on regular
  let U := LinearMap.range (L.comp J)
  have lift {w : Vec K (s+1)} (hw : w ∈ LinearMap.range J) : L w ∈ U := by
    obtain ⟨a,rfl⟩ := hw
    exact LinearMap.mem_range_self (L.comp J) a
  exact ⟨U,⟨L.comp J,inj.comp ji,rfl,(composedPullback L J F).symm ▸ surface⟩,
    contains U (mark ▸ lift xj) (hv ▸ lift yj),LinearMap.range_comp_le_range ..⟩

omit [CharZero K] in
private theorem planeInFourSpace (W : Submodule K (Vec K n)) (rank : finrank K W = 4)
    {x y : Vec K n} (hx : x ∈ W) (hy : y ∈ W) :
    ∃ P : Submodule K (Vec K n), finrank K P = 3 ∧ P ≤ W ∧ x ∈ P ∧ y ∈ P := by
  let a : W := ⟨x,hx⟩
  let b : W := ⟨y,hy⟩
  let A := Submodule.span K (Set.range ![a,b])
  have small : finrank K A ≤ 2 := (finrank_range_le_card ![a,b]).trans_eq (Fintype.card_fin 2)
  have lt : A < ⊤ := lt_of_le_of_ne le_top (fun eq ↦ by rw [eq,finrank_top,rank] at small; omega)
  obtain ⟨f,nf,van⟩ := A.exists_dual_map_eq_bot_of_lt_top lt inferInstance
  let P := f.ker.map W.subtype
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  have rk := (Submodule.equivMapOfInjective W.subtype W.subtype_injective f.ker).finrank_eq
  have inc : A ≤ f.ker := Submodule.map_le_iff_le_comap.mp van.le
  exact ⟨P,by change finrank K (f.ker.map W.subtype) = 3; omega,
    fun _ ⟨v,_,eq⟩ ↦ eq ▸ v.property,
    ⟨a,inc (Submodule.subset_span ⟨0,rfl⟩),rfl⟩,⟨b,inc (Submodule.subset_span ⟨1,rfl⟩),rfl⟩⟩

/-- If W is not contained in the cubic, choose a proper plane in W
through x, then extend it inside the specified ambient section. -/
theorem markedFlag_planeIncidence {F : Poly K n} {V W : Submodule K (Vec K n)} {x : Vec K n}
    {s : ℕ} (ambient : markedIntegralSection F V x s) (hs : 4 ≤ s)
    (rank : finrank K W = 4) (sub : W ≤ V) (through : x ∈ W) (proper : ∃ y ∈ W, eval y F ≠ 0) :
    ∃ P U : Submodule K (Vec K n), finrank K P = 3 ∧ x ∈ P ∧ P ≤ W ∧ P ≤ U ∧ U ≤ V ∧ integralCubicFrameOn F U := by
  obtain ⟨L,u,inj,rfl,mark,geo,on,regular⟩ := ambient
  obtain ⟨y,hy,out⟩ := proper
  obtain ⟨P,dim,pw,xp,yp⟩ := planeInFourSpace W rank through hy
  let Q := P.comap L
  have image : Q.map L = P := Submodule.map_comap_eq_self (pw.trans sub)
  have dimQ : finrank K Q = 3 := (Submodule.equivMapOfInjective L inj Q).finrank_eq.trans (image ▸ dim)
  let b := finBasisOfFinrankEq K Q dimQ
  let T := frameEmbedding b
  have imT : LinearMap.range T = Q := by simp [T,frameEmbedding,LinearMap.range_comp]
  obtain ⟨v,hv⟩ : u ∈ LinearMap.range T := imT.symm ▸ (show L u ∈ P from mark.symm ▸ xp)
  have test : linearPullback T (linearPullback L F) ≠ 0 := by
    obtain ⟨w,hw,eq⟩ := (image.symm ▸ yp : y ∈ Q.map L)
    obtain ⟨z,hz⟩ := (imT.symm ▸ hw : w ∈ LinearMap.range T)
    intro zero
    apply out
    rw [← eq,← hz,← eval_linearPullback,← eval_linearPullback,zero,map_zero]
  obtain ⟨_,extendPlane⟩ := rationalMarkedPlane_gridExtension s hs
  obtain ⟨a,ji,surface⟩ := extendPlane K (linearPullback L F) geo T (frameEmbedding_injective b) test v
    (hv.symm ▸ on) (hv.symm ▸ regular)
  let J := extendTernaryFrame T (fun i ↦ ((a i).val:K))
  let U := LinearMap.range (L.comp J)
  refine ⟨P,U,dim,xp,pw,?_,LinearMap.range_comp_le_range ..,L.comp J,inj.comp ji,rfl,
    (composedPullback L J F).symm ▸ surface⟩
  rintro w hw
  obtain ⟨q,hq,rfl⟩ := (image.symm ▸ hw : w ∈ Q.map L)
  obtain ⟨z,rfl⟩ := (imT.symm ▸ hq : q ∈ LinearMap.range T)
  exact ⟨cubicInfinity K z,congrArg L (extendTernaryFrame_infinity T _ z)⟩

end DimensionGrowth
