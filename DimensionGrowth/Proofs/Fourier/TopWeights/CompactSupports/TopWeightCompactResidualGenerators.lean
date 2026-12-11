/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightLisseResidualStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequenceSerre

/-! A fixed finite family of residual lisse subquotients controls the
ordinary rows of the first compact pushforward at every precision. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

variable (R : Type) [CommRing R] [IsNoetherianRing R]
    {X Y W : Scheme.{0}} [CompactSpace Y] [IrreducibleSpace W] (unib : IsGeometricallyUnibranch W)
    (x : GeometricPoint W) (f : X ⟶ Y) (J : CompactificationOf (Over.mk f)) (j : W ⟶ Y)
    (F : ℕ → EtaleModules.{0,0} R X) (a : ∀ n, F 0 ⟶ F (n+1)) (b : ∀ n, F (n+1) ⟶ F n)
    (z : ∀ n, a n ≫ b n = 0) (ex : ∀ n, (ShortComplex.mk (a n) (b n) (z n)).ShortExact)
    (m : ℕ) (pos : 0 < m) [Finite (R ⧸ Ideal.span ({(m:R)} : Set R))] (ann : m • 𝟙 (F 0) = 0)
local notation "P" => ftlcProperty W R
local notation "G" q:arg => lowerShriekHomology R f J (q) ⋙ etaleModuleInverseImage.{0,0} R j

include unib x ex ann pos in
/-- Subquotients of finitely many residual rows generate the ordinary
compact rows at all precisions for every extension-closed test. The
generators themselves are killed by the original residual exponent. -/
theorem compactRows_finiteResidualGenerators (loc : ∀ (n : ℕ) (q : ℤ),
    ftlcProperty W R ((etaleModuleInverseImage.{0,0} R j).obj ((lowerShriekHomology R f J q).obj (F n)))) :
    ∃ (N : ℕ) (T : Fin N → (P).FullSubcategory), (∀ i, m • 𝟙 (T i).obj = 0) ∧
      ∀ (Q : ObjectProperty (P).FullSubcategory) [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms]
        [Q.IsClosedUnderExtensions], (∀ i, Q (T i)) → ∀ (n : ℕ) (q : ℤ),
          Q (⟨(G q).obj (F n),loc n q⟩ : (P).FullSubcategory) := by
  have : (P).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits (P).ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits (P).ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  let H₀ (n : ℕ) (q : ℤ) : (P).FullSubcategory := ⟨(G q).obj (F n),loc n q⟩
  have kill (q : ℤ) : m • 𝟙 (H₀ 0 q).obj = 0 := by
    change m • 𝟙 ((G q).obj (F 0)) = 0
    rw [←(G q).map_id,←Functor.map_nsmul,ann,Functor.map_zero]
  obtain ⟨N,amp⟩ := exists_isZero_lowerShriekHomology_of_nsmul_id_eq_zero R f J
  let V (i : Fin (N+1)) := H₀ 0 (i:ℕ)
  have fin (i : Fin (N+1)) : Finite (Subobject (V i)) := finite_lisse_subobjects R unib x _ (finite_lisse_stalk_of_annihilator R unib x _ m (kill _))
  have base (q : ℤ) : IsZero (H₀ 0 q) ∨ ∃ i, Nonempty (V i ≅ H₀ 0 q) := by
    by_cases h : q < 0 ∨ (N:ℤ) < q
    · left
      let Z := (etaleModuleInverseImage.{0,0} R j).map_isZero (amp (F 0) m pos ann q h)
      apply (IsZero.iff_id_eq_zero _).2
      apply (P).ι.map_injective
      exact Z.eq_of_src _ _
    · obtain ⟨t,rfl⟩ : ∃ t : ℕ, q = t := ⟨q.toNat,by omega⟩
      exact Or.inr ⟨⟨t,by omega⟩,⟨Iso.refl _⟩⟩
  have step (d : ℕ) (q : ℤ) : ∃ (u : H₀ 0 q ⟶ H₀ (d+1) q) (v : H₀ (d+1) q ⟶ H₀ d q)
      (w : u ≫ v = 0), (ShortComplex.mk u v w).Exact := by
    let u : H₀ 0 q ⟶ H₀ (d+1) q := ObjectProperty.homMk ((G q).map (a d))
    let v : H₀ (d+1) q ⟶ H₀ d q := ObjectProperty.homMk ((G q).map (b d))
    have w : u ≫ v = 0 := by
      apply ObjectProperty.hom_ext
      change (G q).map (a d) ≫ (G q).map (b d) = 0
      rw [←Functor.map_comp,z,Functor.map_zero]
    refine ⟨u,v,w,(P).ι.reflects_exact_of_faithful _ ?_⟩
    exact (singleHomology_exact₂ (derivedLowerShriek.{0,0} f J R) (ex d) q).map (etaleModuleInverseImage.{0,0} R j)
  obtain ⟨c,T,piece,tests⟩ := finite_residual_generators V H₀ base step
  refine ⟨c,T,fun i ↦ ?_,tests⟩
  obtain ⟨l,A,u,v,hm,he⟩ := piece i
  have : Mono ((P).ι.map u) := inferInstance
  have : Epi ((P).ι.map v) := inferInstance
  apply nsmul_id_zero_of_epi ((P).ι.map v) m
  apply (cancel_mono ((P).ι.map u)).mp
  have hz : m • 𝟙 ((P).ι.obj (V l)) = 0 := kill (l:ℕ)
  simpa only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id,
    Category.id_comp,comp_zero,zero_comp] using congrArg (((P).ι.map u) ≫ ·) hz

end DimensionGrowth.Deligne
