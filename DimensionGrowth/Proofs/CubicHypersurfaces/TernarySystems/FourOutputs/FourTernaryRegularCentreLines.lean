/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryLineCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFiniteLifts

/-! In a centre pencil containing an invertible ternary matrix the
singular points are supported on finitely many projective rays. Their
column spaces determine every projective line on the projected surface. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

theorem fourTernary_pencilBasis {n : ℕ} (V : Submodule k (Vec k n)) (two : finrank k V=2)
    (u : Vec k n) (hu : u∈V) (nu : u≠0) : ∃ v∈V,v∉k ∙ u ∧ ∀ x∈V,∃ a b : k,x=a • u+b • v := by
  have fail : ¬V≤k ∙ u := fun incl ↦ by
    have rank := Submodule.finrank_mono incl
    rw [two,finrank_span_singleton nu] at rank;omega
  obtain ⟨v,hv,off⟩ : ∃ v∈V,v∉k ∙ u := by by_contra! sub;exact fail (fun x hx ↦ sub x hx)
  have left := (Submodule.span_singleton_le_iff_mem u V).mpr hu
  have right := (Submodule.span_singleton_le_iff_mem v V).mpr hv
  have span : k ∙ u ⊔ k ∙ v=V := Submodule.eq_of_le_of_finrank_le (sup_le left right)
    (by rw [Submodule.finrank_sup_span_singleton off,finrank_span_singleton nu,two])
  refine ⟨v,hv,off,fun x hx ↦ ?_⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (span.symm ▸ hx)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,rfl⟩

theorem fourTernary_regularCentre_imageLines [IsAlgClosed k] (T : NormalForms k 3 4) (free : T.base=∅)
    (L : Vec k 6 →ₗ[k] Vec k 4) (width : finrank k L.ker=2) (values : ∀ x,L (sixTernarySquare x)=T.mapValue x)
    (regular : ∃ u∈L.ker,(sixTernarySymmetric u).det≠0) :
    ∃ E : Finset (Submodule k (Vec k 4)), ∀ W : Submodule k (Vec k 4),finrank k W=2 →
      (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range T.mapValue)) → W∈E := by
  obtain ⟨u,centre,det⟩ := regular
  have nu : u≠0 := fun h ↦ det (by rw [h,map_zero,Matrix.det_zero])
  obtain ⟨v,_,_,coords⟩ := fourTernary_pencilBasis L.ker width u centre nu
  let P := ternaryPencilDet u v
  have nz : P≠0 := by
    intro zero
    have root : P.eval 0=0 := zero ▸ Polynomial.eval_zero
    rw [show P=ternaryPencilDet u v from rfl,ternaryPencilDet_eval,zero_smul,add_zero] at root
    exact det root
  let A (c : Vec k 6) := (sixTernarySymmetric c).mulVecLin.range
  let W (c : Vec k 6) := Submodule.span k (T.mapValue '' (A c : Set _))
  have scale (c : Vec k 6) (s : k) (ns : s≠0) : W (s • c)=W c := by
    have eq : A (s • c)=A c := by
      change (sixTernarySymmetric (s • c)).mulVecLin.range=_
      rw [map_smul,show (s • sixTernarySymmetric c).mulVecLin=s • (sixTernarySymmetric c).mulVecLin from LinearMap.ext fun x ↦ by change (s • sixTernarySymmetric c) *ᵥ x=s • (sixTernarySymmetric c *ᵥ x);rw [Matrix.smul_mulVec],LinearMap.range_smul _ _ ns]
    simp only [W,eq]
  refine ⟨insert (W v) (P.roots.toFinset.image (fun s ↦ W (u+s • v))),?_⟩
  intro Z dim inside
  obtain ⟨c,mem,nc,rank,hZ⟩ := fourTernary_imageLine_centre T free L values Z dim inside
  change Z=W c at hZ
  rw [hZ]
  obtain ⟨a,b,eq⟩ := coords c mem
  by_cases zero : a=0
  · have line : c=b • v := by simpa only [zero,zero_smul,zero_add] using eq
    have nb : b≠0 := fun h ↦ nc (by rw [line,h,zero_smul])
    rw [line,scale _ _ nb];exact Finset.mem_insert_self ..
  let s := b/a
  have scaled : c=a • (u+s • v) := by
    rw [smul_add,smul_smul,show a*s=b from by dsimp [s];field_simp,eq]
  have sing : (sixTernarySymmetric c).det=0 := by
    by_contra bad
    have full := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr bad))
    rw [rank] at full; contradiction
  have root : P.eval s=0 := by
    rw [scaled,map_smul,Matrix.det_smul] at sing
    exact (ternaryPencilDet_eval u v s).trans ((mul_eq_zero.mp sing).resolve_left (pow_ne_zero _ zero))
  rw [scaled,scale _ _ zero]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr root),rfl⟩)

end DimensionGrowth
