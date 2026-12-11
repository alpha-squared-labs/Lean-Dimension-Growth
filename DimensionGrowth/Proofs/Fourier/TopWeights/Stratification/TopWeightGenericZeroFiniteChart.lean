/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightReducedGenericZero
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! Choose one normal affine parameter open in the reduced zero-dimensional
radicial model, with the entire source finite étale over this open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 210000

/-- On an integral variety over a perfect field, an étale locus over a
nonempty parameter open contains one normal affine base over which the
entire morphism is finite étale. -/
theorem exists_finiteEtaleNormalOpen {k : Type} [Field k] [PerfectField k] {X S : Scheme.{0}} [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] (p : X ⟶ S) [QuasiCompact p]
    (W : S.Opens) (mem : genericPoint S ∈ W) [Etale (p ∣_ W)] :
    ∃ V : S.Opens, IsAffineOpen V ∧ genericPoint S ∈ V ∧ IsNormal V.toScheme ∧ IsFinite (p ∣_ V) ∧ Etale (p ∣_ V) := by
  have : Nonempty W.toScheme := ⟨⟨_,mem⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  obtain ⟨U,dense,fin⟩ := exists_dense_open_isFinite_of_quasiFinite (p ∣_ W)
  let E := W.ι ''ᵁ U
  let e := morphismRestrictRestrict p W U
  have : IsFinite (p ∣_ E) := (MorphismProperty.arrow_mk_iso_iff (P:=@IsFinite) e).mp fin
  have : Etale (p ∣_ E) := (MorphismProperty.arrow_mk_iso_iff (P:=@Etale) e).mp (inferInstanceAs (Etale ((p ∣_ W) ∣_ U)))
  have inE : genericPoint S ∈ E := ((genericPoint_spec S).mem_open_set_iff E.isOpen).mpr
    (by rw [Set.univ_inter]; obtain ⟨z,hz⟩ := dense.nonempty; exact ⟨W.ι z,W.ι.apply_mem_image_iff.mpr hz⟩)
  have smooth : genericPoint S ∈ s.smoothLocus := ((genericPoint_spec S).mem_open_set_iff s.smoothLocus.isOpen).mpr
    (by simpa only [Set.univ_inter] using s.dense_smoothLocus_of_perfectField.nonempty)
  obtain ⟨V,aff,v,sub⟩ := exists_isAffineOpen_mem_and_subset (show genericPoint S ∈ E ⊓ s.smoothLocus from ⟨inE,smooth⟩)
  let U' := E.ι ⁻¹ᵁ V
  have le : V ≤ E := le_trans sub inf_le_left
  have eq : E.ι ''ᵁ U' = V := (E.functor_map_eq_inf V).trans (inf_eq_left.mpr le)
  let e' := morphismRestrictRestrict p E U' ≪≫ morphismRestrictEq p eq
  have : Smooth (V.ι ≫ s) := by
    rw [←Scheme.Hom.smoothLocus_eq_top_iff,←Scheme.Hom.preimage_smoothLocus_eq V.ι s]
    exact top_unique fun t _ ↦ (sub t.property).2
  exact ⟨V,aff,v,isNormal_of_smooth_over_field (V.ι ≫ s),
    (MorphismProperty.arrow_mk_iso_iff (P:=@IsFinite) e').mp (inferInstanceAs (IsFinite ((p ∣_ E) ∣_ U'))),
    (MorphismProperty.arrow_mk_iso_iff (P:=@Etale) e').mp (inferInstanceAs (Etale ((p ∣_ E) ∣_ U')))⟩

/-- After a finite radicial change of the parameters the actual reduced
pullback of a family with zero-dimensional generic fibre is finite étale
over a normal affine open of the cover. -/
theorem exists_radicialFiniteEtaleNormalChart {k : Type} [Field k] [PerfectField k] {X S : Scheme.{0}} [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (bound : topologicalKrullDim (f.fiber (genericPoint S)) ≤ 0) :
    ∃ (V : S.Opens) (_ : (V : Set S).Nonempty) (T : Scheme.{0}) (θ : T ⟶ V) (_ : IsFinite θ)
      (_ : UniversalHomeomorphism θ) (_ : IsIntegral T) (_ : IsAffine T),
      let P := pullback (θ ≫ V.ι) f
      let p := P.nilradical.subschemeι ≫ pullback.fst (θ ≫ V.ι) f
      ∃ W : T.Opens, IsAffineOpen W ∧ genericPoint T ∈ W ∧ IsNormal W.toScheme ∧ IsFinite (p ∣_ W) ∧ Etale (p ∣_ W) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨V,ne,T,θ,fin,rad,it,aff,W,_,mem,et⟩ := exists_radicialEtaleOpen_of_genericDim_zero f bound
  let P := pullback (θ ≫ V.ι) f
  let p := P.nilradical.subschemeι ≫ pullback.fst (θ ≫ V.ι) f
  have : LocallyOfFiniteType θ := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType θ).mp fin).2
  exact ⟨V,ne,T,θ,fin,rad,it,aff,exists_finiteEtaleNormalOpen (θ ≫ V.ι ≫ s) p W mem⟩

end DimensionGrowth
