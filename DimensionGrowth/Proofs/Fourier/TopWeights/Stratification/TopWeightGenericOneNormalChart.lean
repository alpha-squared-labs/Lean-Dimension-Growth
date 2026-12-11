/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightRadicialSmoothExcision
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericZeroFiniteChart
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests
import StacksFrontier.Topology.Dimension.Krull

/-! The actual reduced base change over a normal affine open of the finite
radicial parameter cover. Its generic fibre is empty or its smooth open
survives restriction and lies in a single irreducible source. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

/-- For an irreducible family of bounded generic dimension, a finite
universal homeomorphism supplies an actual reduced cartesian family which,
on a normal affine parameter open, has empty generic fibre or contains a
nonempty smooth open. -/
theorem exists_radicialNormalChart_of_genericDimension {k : Type} [Field k] [PerfectField k] {X S : Scheme.{0}}
    [IrreducibleSpace X] [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : X ⟶ S) [LocallyOfFiniteType g] [QuasiCompact g] (n : ℕ) (bound : topologicalKrullDim (g.fiber (genericPoint S)) ≤ n) :
    ∃ (V : S.Opens) (_ : (V : Set S).Nonempty) (T : Scheme.{0}) (θ : T ⟶ V) (_ : IsFinite θ)
      (_ : UniversalHomeomorphism θ) (_ : IsIntegral T) (_ : IsAffine T),
      let P := pullback (θ ≫ V.ι) g
      let p := P.nilradical.subschemeι ≫ pullback.fst (θ ≫ V.ι) g
      ∃ W : T.Opens, IsAffineOpen W ∧ genericPoint T ∈ W ∧ IsNormal W.toScheme ∧
        ∃ it : IsIntegral W.toScheme, letI := it
          topologicalKrullDim ((p ∣_ W).fiber (genericPoint W.toScheme)) ≤ n ∧
            (topologicalKrullDim ((p ∣_ W).fiber (genericPoint W.toScheme)) ≤ 0 ∨
              IrreducibleSpace (p ⁻¹ᵁ W).toScheme ∧ ∃ C : (p ⁻¹ᵁ W).toScheme.Opens,
                (C : Set (p ⁻¹ᵁ W).toScheme).Nonempty ∧ Smooth (C.ι ≫ p ∣_ W)) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨V,ne,T,θ,fin,rad,it,aff,vfin,vhome,flat,fp,dim,O,sm,dense,_⟩ :=
    exists_radicialSmoothOpen_with_closedBoundary g n bound
  let P := pullback (θ ≫ V.ι) g
  let r := P.nilradical.subschemeι
  let p := r ≫ pullback.fst (θ ≫ V.ι) g
  let v : P.nilradical.subscheme ⟶ pullback V.ι g := pullback.lift (p ≫ θ) (r ≫ pullback.snd (θ ≫ V.ι) g)
    (by dsimp [p]; rw [Category.assoc,Category.assoc,pullback.condition]; rfl)
  have : UniversalHomeomorphism v := vhome
  have home := UniversalHomeomorphism.universally_isHomeomorph (f:=v) _ _ _ IsPullback.of_id_snd
  have : PreirreducibleSpace P.nilradical.subscheme :=
    ((pullback.snd V.ι g).isOpenEmbedding.comp home.isOpenEmbedding).preirreducibleSpace
  have : LocallyOfFiniteType θ := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp fin).2
  let t := θ ≫ V.ι ≫ s
  have : LocallyOfFiniteType t := locallyOfFiniteType_comp θ (V.ι ≫ s)
  obtain ⟨x,hx⟩ := t.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨W,wa,w,sub⟩ := exists_isAffineOpen_mem_and_subset hx
  have mem : genericPoint T ∈ W := ((genericPoint_spec T).mem_open_set_iff W.isOpen).mpr (by rw [Set.univ_inter]; exact ⟨x,w⟩)
  have : Smooth (W.ι ≫ t) := by
    rw [←Scheme.Hom.smoothLocus_eq_top_iff,←Scheme.Hom.preimage_smoothLocus_eq W.ι t]
    exact top_unique fun a _ ↦ sub a.property
  have : Nonempty W.toScheme := ⟨⟨x,w⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let A := p ⁻¹ᵁ W
  have le := Fourier.dimension_over_open p (p ∣_ W) A.ι W.ι (morphismRestrict_ι p W)
  refine ⟨V,ne,T,θ,fin,rad,it,aff,W,wa,mem,isNormal_of_smooth_over_field (W.ι ≫ t),inferInstance,le.trans dim,?_⟩
  cases isEmpty_or_nonempty (p ⁻¹' {genericPoint T}) with
  | inl empty =>
    left
    have emp : IsEmpty (p.fiber (genericPoint T)) := ⟨fun y ↦ empty.false (p.fiberHomeo _ y)⟩
    exact le.trans (by rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).mpr emp]; exact bot_le)
  | inr live =>
    obtain ⟨y,hy⟩ := dense.nonempty
    have inW : p y.val ∈ W := (show p y.val = genericPoint T from y.property).symm ▸ mem
    let j := O.ι ∣_ A
    have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (O.ι ∣_ A))
    have : IrreducibleSpace P.nilradical.subscheme := ⟨⟨y.val⟩⟩
    have : Nonempty A.toScheme := ⟨⟨y.val,inW⟩⟩
    have : Smooth (O.ι ≫ p) := sm
    have smooth : Smooth (j ≫ p ∣_ W) := by
      rw [←morphismRestrict_comp]
      infer_instance
    have : Smooth (j.opensRange.ι ≫ p ∣_ W) := by
      rw [←j.isoOpensRange_inv_comp,Category.assoc]
      exact smooth_comp _ _
    refine Or.inr ⟨A.ι.isOpenEmbedding.irreducibleSpace,j.opensRange,?_,this⟩
    let z : (O.ι ⁻¹ᵁ A).toScheme := ⟨⟨y.val,hy⟩,inW⟩
    exact ⟨j z,⟨z,rfl⟩⟩

/-- In generic dimension at most one on an irreducible source, a finite
universal homeomorphism supplies an actual reduced cartesian family which,
on a normal affine parameter open, has empty generic fibre or contains a
nonempty smooth open. -/
theorem exists_radicialNormalOneChart {k : Type} [Field k] [PerfectField k] {X S : Scheme.{0}}
    [IrreducibleSpace X] [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : X ⟶ S) [LocallyOfFiniteType g] [QuasiCompact g] (bound : topologicalKrullDim (g.fiber (genericPoint S)) ≤ 1) :
    ∃ (V : S.Opens) (_ : (V : Set S).Nonempty) (T : Scheme.{0}) (θ : T ⟶ V) (_ : IsFinite θ)
      (_ : UniversalHomeomorphism θ) (_ : IsIntegral T) (_ : IsAffine T),
      let P := pullback (θ ≫ V.ι) g
      let p := P.nilradical.subschemeι ≫ pullback.fst (θ ≫ V.ι) g
      ∃ W : T.Opens, IsAffineOpen W ∧ genericPoint T ∈ W ∧ IsNormal W.toScheme ∧
        ∃ it : IsIntegral W.toScheme, letI := it
          topologicalKrullDim ((p ∣_ W).fiber (genericPoint W.toScheme)) ≤ 1 ∧
            (topologicalKrullDim ((p ∣_ W).fiber (genericPoint W.toScheme)) ≤ 0 ∨
              IrreducibleSpace (p ⁻¹ᵁ W).toScheme ∧ ∃ C : (p ⁻¹ᵁ W).toScheme.Opens,
                (C : Set (p ⁻¹ᵁ W).toScheme).Nonempty ∧ Smooth (C.ι ≫ p ∣_ W)) := by
  simpa only [Nat.cast_one] using exists_radicialNormalChart_of_genericDimension s g 1 (by simpa only [Nat.cast_one] using bound)

end DimensionGrowth
