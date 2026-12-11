/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperStalkFiniteDimension
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFamilyConstructibility
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveMiddleCohomology
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveMiddleCohomology
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzQuadricCubicFibres
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteModelCritical
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
import Mathlib.RingTheory.Nakayama

/-! The uniform rank input in Katz, Theorem 15. On a proper geometric fibre,
reduction at precision two bounds the rational stalk. Constructibility is
applied on the coefficient scheme over the integers. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MvPolynomial Module
open Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleSpecialization EtaleCompactSections EtaleSiteComparison
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize MvPolynomial.gradedAlgebra

private theorem rank_le_residue_card (ℓ : ℕ) [Fact ℓ.Prime] (M N : ModuleCat.{0} ℤ_[ℓ])
    [Module.Finite ℤ_[ℓ] M] [Finite N] (f : M ⟶ N)
    (divide : ∀ x, f x = 0 → ∃ y : M, ℓ • y = x) :
    finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) ≤ Nat.card N := by
  classical
  let T := LinearMap.range f.hom
  let g (a : T) : M := a.property.choose
  have val (a : T) : f (g a) = a.val := a.property.choose_spec
  let U := Submodule.span ℤ_[ℓ] (Set.range g)
  let I := IsLocalRing.maximalIdeal ℤ_[ℓ]
  have covers : (⊤ : Submodule ℤ_[ℓ] M) ≤ U ⊔ I • ⊤ := by
    intro x _
    let a : T := ⟨f x,x,rfl⟩
    obtain ⟨y,hy⟩ := divide (x-g a) (by rw [map_sub,val]; exact sub_self _)
    apply Submodule.mem_sup.mpr
    refine ⟨g a,Submodule.subset_span ⟨a,rfl⟩,x-g a,?_,by abel⟩
    rw [← hy,← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
    apply Submodule.smul_mem_smul _ (Submodule.mem_top (x := y))
    change (ℓ : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal _
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  have spans : U = ⊤ := top_unique (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal _).symm) covers)
  let gen := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] M 1
  have spanQ : Submodule.span ℚ_[ℓ] (Set.range (gen ∘ g)) = ⊤ := by
    rw [Set.range_comp,← Submodule.baseChange_span,show Submodule.span ℤ_[ℓ] (Set.range g) = ⊤ from spans,
      Submodule.baseChange_top]
  let _ := Fintype.ofFinite T
  apply (finrank_le_of_span_eq_top spanQ).trans
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun a : T ↦ a.val) Subtype.val_injective

/-- In every degree on the actual proper morphism, the size of its geometric
mod-ℓ cohomology gives an upper bound for the rational stalk dimension. -/
theorem properStalk_rank_le_cyclicCard {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    finrank ℚ_[ℓ] (rationalStalk ℓ (directImageTower ℓ f i) (Scheme.pointSmallEtale s)) ≤
      Nat.card (Sheaf.H.{0} ((constantSheaf (pullback f s : Scheme.{0}).smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ZMod ℓ))) i) := by
  let V := directImageTower ℓ f i ⋙ (Scheme.pointSmallEtale s).sheafFiber
  have := properAdicStalk_finite ℓ f s i
  have : Finite (V.obj (op 0)) := EtaleBaseChange.finite_stalkTower_of_stacks0GLH
    f s ℓ (Marmon.proper_torsionBaseChange f) (EtaleBaseChange.compactFinitenessBoundedBelow_proved _) i _
  have card := Nat.card_congr (EtaleBaseChange.stalkCyclicCohomologyEquiv f s ℓ
    (Marmon.proper_torsionBaseChange f) 0 i).toEquiv
  let size (m : ℕ) := Nat.card (Sheaf.H.{0} ((constantSheaf (pullback f s : Scheme.{0}).smallEtaleTopology
    AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod m))) i)
  change Nat.card (V.obj (op 0)) = size (ℓ^(0+1)) at card
  exact (rank_le_residue_card ℓ _ _ (limit.π V (op 0)) (properAdicStalk_divide ℓ f s i)).trans_eq
    (card.trans (congrArg size (pow_one ℓ)))

local notation "Ab₀" => AddCommGrpCat.{0}
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "U₁" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "Λ" => ZMod 2

local instance (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology Ab₁ :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Z : Scheme.{0}) : HasExt.{1} (Sheaf Z.smallEtaleTopology Ab₁) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Z.smallEtaleTopology Ab₁
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Z.smallEtaleTopology Ab₁
  exact hasExt_of_enoughInjectives.{1} _

private def binaryClassLift (Z : Scheme.{0}) (i : ℕ) :
    Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology Ab₀).obj (.of Λ)) i ≃+
      Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology Ab₁).obj (.of (ULift.{1} Λ))) i := by
  let J := Z.smallEtaleTopology
  have : J.PreservesSheafification U₁ := (smallEtaleCoefficientLiftProperties Z).1
  exact (smallEtaleClassLift _ i).trans (((Sheaf.functorH.{1} J i).mapIso
    ((constantCommuteCompose J U₁).app (AddCommGrpCat.of Λ))).addCommGroupIsoToAddEquiv)

variable {r b : ℕ} (n : ℕ)
local notation "B" => Marmon.familySite n r b
local notation "S" => Spec (.of (Marmon.ParameterRing n r b))
local notation "base" => (B).obj (S) Marmon.familySite_contains_base
local notation "bin" => AddCommGrpCat.of (ULift.{1} Λ)

private theorem uniformStalkCard (F : EtaleModules.{0,0} Λ (S))
    (hc : IsBigSiteConstructibleEtaleModule (B) (base) Λ F) :
    ∃ D : ℕ, ∀ x : GeometricPoint (S), Nat.card (((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{1} Λ)).obj F : ModuleCat.{1} Λ) ≤ D := by
  let G := (etaleModulesToSmallEtale.{0,0} (B) (base) Λ).obj F
  have : CompactSpace (base).obj := inferInstanceAs (CompactSpace (S))
  have : QuasiSeparatedSpace (base).obj := inferInstanceAs (QuasiSeparatedSpace (S))
  obtain ⟨D,bound⟩ := EtaleStalkRank.uniform (B) (base) Λ G hc
  refine ⟨2^D,fun x ↦ ?_⟩
  let N := ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{1} Λ)).obj F
  have : Module.Finite Λ N := finite_sheafFiber_of_isConstructibleEtaleSiteModuleSheaf (B) (base) Λ F hc x
  let E := SmallEtale.sheafEquiv (B) (S) Marmon.familySite_contains_base (ModuleCat.{1} Λ)
  let st := ((sheafEquivCompSheafFiberIso.{0,1,0} (B) (base) Λ x).app (E.inverse.obj F)).symm ≪≫
    (Scheme.pointSmallEtale x.hom).sheafFiber.mapIso (E.counitIso.app F)
  have rank : finrank Λ N ≤ D := st.toLinearEquiv.finrank_eq.symm.le.trans (bound x)
  change Nat.card N ≤ _
  rw [Module.natCard_eq_pow_finrank (K := Λ),Nat.card_eq_fintype_card,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) rank

/-- In fixed multidegree and cohomological degree the mod-two cohomology of
every projective system over every algebraically closed field has uniformly
bounded cardinality. Nilpotents and reducible members are allowed. -/
theorem projectiveBinaryCard_uniform (ds : Fin r → Fin (b+1)) (i : ℕ) :
    ∃ D : ℕ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (fs : Fin r → Poly Ω n)
      (hom : ∀ j, (fs j).IsHomogeneous (ds j)),
      let Z := (Arrow.mk (Marmon.projectiveProjection Ω fs (fun j ↦ (ds j).val) hom)).left
      Nat.card (Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology Ab₀).obj (.of Λ)) i) ≤ D := by
  let f := Marmon.universalProjection (n := n) ds
  obtain ⟨D,bound⟩ := uniformStalkCard n _ (Marmon.universalDirectImage_constructible (n := n) ds i)
  refine ⟨D,?_⟩
  intro Ω _ _ fs hom
  let x : GeometricPoint (S) := { residueField := Ω, hom := Spec.map (CommRingCat.ofHom (Marmon.specializeCoefficients fs)) }
  let Z := (Arrow.mk (Marmon.projectiveProjection Ω fs (fun j ↦ (ds j).val) hom)).left
  let Fib := (pullback f x.hom : Scheme.{0})
  let cart := Marmon.projectiveProjection_specialize fs ds hom
  let iso : Z ≅ Fib := cart.choose_spec.isoPullback
  let comparison := Marmon.geometricParameterStalkFibreIso ds x (Marmon.proper_torsionBaseChange f) i ≪≫
    (Sheaf.functorH.{1} Fib.smallEtaleTopology i).mapIso (Marmon.inverseConstantBinary (pullback.fst f x.hom)) ≪≫
    Marmon.constantCohomologyAlongIso iso i
  have card := Nat.card_congr ((binaryClassLift Z i).trans comparison.addCommGroupIsoToAddEquiv.symm).toEquiv
  change Nat.card (Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology Ab₀).obj (.of Λ)) i) ≤ _
  rw [card]
  exact bound x

namespace ProjectivePencil
variable {n}

private abbrev qcDegrees : Fin 3 → Fin 4 := ![2,3,1]

private theorem quadricCubic_binaryCard {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω]
    (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
    (s : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) (i D : ℕ)
    (bound : ∀ (gs : Fin 3 → Poly Ω (n+1)) (hg : ∀ j, (gs j).IsHomogeneous (qcDegrees j)),
      let Z := (Arrow.mk (Marmon.projectiveProjection Ω gs (fun j ↦ (qcDegrees j).val) hg)).left
      Nat.card (Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology Ab₀).obj (.of Λ)) i) ≤ D) :
    let Z := (pullback (quadricCubic q f v hq hf).projection s : Scheme.{0})
    Nat.card (Sheaf.H.{0} ((constantSheaf Z.smallEtaleTopology Ab₀).obj (.of Λ)) i) ≤ D := by
  let P := quadricCubic q f v hq hf
  let h := (Spec.preimage s).hom
  let gs := fun j ↦ map h (P.pencilEquations j)
  have hg (j : Fin 3) : (gs j).IsHomogeneous (qcDegrees j) := by
    fin_cases j
    · exact (hq.map Polynomial.C).map h
    · exact (hf.map Polynomial.C).map h
    · exact ((P.homH.map Polynomial.C).sub ((P.homD.map Polynomial.C).C_mul Polynomial.X)).map h
  let Z := (Arrow.mk (Marmon.projectiveProjection Ω gs (fun j ↦ (qcDegrees j).val) hg)).left
  let Y := (pullback P.projection s : Scheme.{0})
  let e : Z ≅ Y := P.pencilFibreIso h ≪≫ pullback.congrHom rfl (Spec.map_preimage s)
  let c := (binaryClassLift Y i).trans ((Marmon.constantCohomologyAlongIso e i).addCommGroupIsoToAddEquiv.trans
    (binaryClassLift Z i).symm)
  exact (Nat.card_congr c.toEquiv).le.trans (bound gs hg)

/-- A uniform bound for the mod-two cohomology cardinalities of all quadric–cubic
pencils in the given ambient dimension. The point may lie above the generic
parameter and the fibre may be singular or disconnected. -/
theorem quadricCubic_binaryCard_uniform (n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] (q f : Poly k (n+1)) (v : Vec k n)
      (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      [NeZero (2 : Ω)] (s : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) (i : ℕ),
      let Y := (pullback (quadricCubic q f v hq hf).projection s : Scheme.{0})
      Nat.card (Sheaf.H.{0} ((constantSheaf Y.smallEtaleTopology Ab₀).obj (.of Λ)) i) ≤ D := by
  classical
  choose c hc using fun j : Fin (2*n+1) ↦ projectiveBinaryCard_uniform (n+1) qcDegrees j.val
  let D := Finset.univ.sup c
  refine ⟨max D 1,?_⟩
  intro k _ q f v hq hf Ω _ _ _ s i
  let P := quadricCubic q f v hq hf
  let Y := (pullback P.projection s : Scheme.{0})
  by_cases hi : i ≤ 2*n
  · let j : Fin (2*n+1) := ⟨i,by omega⟩
    exact (quadricCubic_binaryCard q f v hq hf s i (c j) (hc j Ω)).trans
      ((Finset.le_sup (f := c) (Finset.mem_univ j)).trans (le_max_left ..))
  · let π := pullback.snd P.projection s
    have : IsProper π := MorphismProperty.pullback_snd _ _ inferInstance
    have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
    have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated π
    have dim := P.pencilFibre_dimension n
      (fun _ ↦ (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ (n+1))) s
    have zero := fourierGeometricQcqsVanishing n π dim 1 _
      (by simpa only [pow_one] using finiteModelConstant_annihilator Y) i (by omega)
    have : Subsingleton (Sheaf.H.{0} ((constantSheaf Y.smallEtaleTopology Ab₀).obj (.of Λ)) i) :=
      (binaryClassLift Y i).injective.subsingleton
    exact Nat.card_unique.le.trans (le_max_right ..)

/-- One rank bound for all rational binary stalks of all quadric–cubic
pencils in the given ambient dimension. The point may lie above the generic
parameter and the fibre may be singular or disconnected. -/
theorem quadricCubic_stalkRank_uniform (n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] (q f : Poly k (n+1)) (v : Vec k n)
      (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      [NeZero (2 : Ω)] (s : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) (i : ℕ),
      finrank ℚ_[2] (rationalStalk 2 (directImageTower 2 (quadricCubic q f v hq hf).projection i)
        (Scheme.pointSmallEtale s)) ≤ D := by
  obtain ⟨D,bound⟩ := quadricCubic_binaryCard_uniform n
  exact ⟨D,fun k _ q f v hq hf Ω _ _ _ s i ↦
    (properStalk_rank_le_cyclicCard (quadricCubic q f v hq hf).projection s 2 i).trans (bound k q f v hq hf Ω s i)⟩

/-- The numerical alternative in Katz's wild-inertia lemma, simultaneously
for every geometric stalk of the given proper pencil. -/
def stalkRanksBelowCharacteristic {k : Type} [Field k] {r : ℕ}
    (P : ProjectivePencil k n r) (p : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2 : Ω)]
    (s : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) (i : ℕ),
    2 ^ finrank ℚ_[2] (rationalStalk 2 (directImageTower 2 P.projection i) (Scheme.pointSmallEtale s)) < p

theorem quadricCubic_ranksBelowCharacteristic (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], N < ringChar k →
      ∀ (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3),
      (quadricCubic q f v hq hf).stalkRanksBelowCharacteristic (ringChar k) := by
  obtain ⟨D,bound⟩ := quadricCubic_stalkRank_uniform n
  exact ⟨2^D,fun k _ large q f v hq hf Ω _ _ _ s i ↦
    (Nat.pow_le_pow_right (by decide : 0 < 2) (bound k q f v hq hf Ω s i)).trans_lt large⟩

end ProjectivePencil
end DimensionGrowth.Katz
