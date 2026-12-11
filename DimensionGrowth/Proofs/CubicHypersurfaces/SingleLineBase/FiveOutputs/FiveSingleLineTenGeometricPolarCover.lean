/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenMarkedPolarNet
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Bounded projective pencil covers over a coefficient extension descend
to the original field by intersecting each pencil with its rational points. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def extendedPolarNet {k : Type} [Field k] (E : Type) [Field E] [Algebra k E] {n : ℕ}
    (W : Submodule k (Poly k n)) : Submodule E (Poly E n) :=
  Submodule.span E ((MvPolynomial.map (algebraMap k E)) '' (W : Set _))

theorem extendedPolarNet_finrank {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (W : Submodule k (Poly k n)) : finrank E (extendedPolarNet E W)=finrank k W := by
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ:=Fin n) k E).toLinearEquiv
  have ext : (W.baseChange E).map e.toLinearMap=extendedPolarNet E W := by
    nth_rw 1 [←Submodule.span_eq W]
    rw [Submodule.baseChange_span,Submodule.map_span,Set.image_image]
    congr 2
    funext p
    simp [e]
  rw [←ext,e.finrank_map_eq]
  exact (Submodule.toBaseChange.toLinearEquiv E W).symm.finrank_eq.trans (Module.finrank_baseChange ..)

/-- No definition over the ground field is needed for the individual
pencils. Their inverse images give ordinary ground-field linear spaces. -/
theorem lowPolarPencilCover_of_extension {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (covered : lowPolarPencilCover (extendedPolarNet E W)) :
    lowPolarPencilCover W := by
  classical
  let : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  let V := extendedPolarNet E W
  let extend (q : W) : V := ⟨MvPolynomial.map (algebraMap k E) q.val,Submodule.subset_span ⟨q.val,q.property,rfl⟩⟩
  let pre (U : Submodule E V) : Submodule k W := {
    carrier := {q | extend q∈U}
    zero_mem' := by
      change extend 0∈U
      rw [show extend 0=0 from Subtype.ext (map_zero _)]
      exact U.zero_mem
    add_mem' := fun {a b} ha hb ↦ by
      have add : extend (a+b)=extend a+extend b := Subtype.ext (map_add ..)
      change extend (a+b)∈U
      rw [add];exact U.add_mem ha hb
    smul_mem' := fun t {a} ha ↦ by
      have scalar : extend (t • a)=algebraMap k E t • extend a := Subtype.ext (by
        change MvPolynomial.map (algebraMap k E) (t • a.val)=algebraMap k E t • MvPolynomial.map (algebraMap k E) a.val
        rw [smul_eq_C_mul,smul_eq_C_mul,map_mul,MvPolynomial.map_C])
      change extend (t • a)∈U
      rw [scalar];exact U.smul_mem _ ha }
  obtain ⟨list,bound,ranks,low⟩ := covered
  refine ⟨list.image pre,Finset.card_image_le.trans bound,?_,?_⟩
  · intro T mem
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp mem
    have proper : pre U≠⊤ := by
      intro top
      have inc : V≤U.map V.subtype := Submodule.span_le.mpr (by
        rintro _ ⟨q,hq,rfl⟩
        exact ⟨extend ⟨q,hq⟩,show (⟨q,hq⟩:W)∈pre U from top ▸ Submodule.mem_top,rfl⟩)
      have eq : U=⊤ := top_unique (fun p _ ↦ by
        obtain ⟨q,hq,eq⟩ := inc p.property
        exact (Subtype.ext eq : q=p) ▸ hq)
      have d := ranks U hu
      rw [eq,finrank_top,extendedPolarNet_finrank,dim] at d
      omega
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top,dim] at lt;omega
  intro q small
  have rank : effective (extend q).val≤2 := (effective_baseChange q.val).trans_le small
  obtain ⟨U,hu,hit⟩ := low (extend q) rank
  exact ⟨pre U,Finset.mem_image_of_mem _ hu,hit⟩

/-- A marked isotropic point may be chosen over an extension: the counted
pencils and their associated difference spaces remain over the ground field. -/
theorem geometricRankOneBasePoint_lowPolarPencils {k E : Type} [Field k] [Field E] [Infinite E]
    [Algebra k E] {n : ℕ} (W : Submodule k (Poly k n)) (dim : finrank k W=3)
    (hom : ∀ q∈W,q.IsHomogeneous 2) (regular : ∃ p : W,3≤effective p.val) (x l : Vec E n)
    (nl : l≠0) (iso : l ⬝ᵥ x=0) (line : ∀ q : extendedPolarNet E W,(quadricHessian E n q.val) *ᵥ x∈E ∙ l)
    (live : ∃ q : extendedPolarNet E W,(quadricHessian E n q.val) *ᵥ x≠0) : lowPolarPencilCover W := by
  apply lowPolarPencilCover_of_extension (E:=E) W dim
  have extHom : extendedPolarNet E W≤homogeneousSubmodule (Fin n) E 2 := Submodule.span_le.mpr (by
    rintro _ ⟨q,hq,rfl⟩;exact (hom q hq).map (algebraMap k E))
  obtain ⟨p,high⟩ := regular
  have mem : MvPolynomial.map (algebraMap k E) p.val∈extendedPolarNet E W :=
    Submodule.subset_span ⟨p.val,p.property,rfl⟩
  exact rankOneBasePoint_lowPolarPencils (extendedPolarNet E W) ((extendedPolarNet_finrank (E:=E) W).trans dim)
    (fun _ h ↦ extHom h) ⟨⟨_,mem⟩,(effective_baseChange (E:=E) p.val).symm ▸ high⟩ x l nl iso line live

end DimensionGrowth
