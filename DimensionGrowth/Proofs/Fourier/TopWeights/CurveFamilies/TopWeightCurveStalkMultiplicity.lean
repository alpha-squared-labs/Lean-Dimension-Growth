/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveWeightMultiplicity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveSheafBound

/-! The pure weight multiplicities of the actual arithmetic stalks of a
mixed lisse ℓ-adic sheaf on a smooth geometrically connected affine curve. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped Classical

variable (B : BigEtaleSite.{0}) (U : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.obj U.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian U.obj] [Fact ℓ.Prime] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f]

/-- The same continuous monodromy representation of a mixed realizable lisse
sheaf has its exact rational stalk polynomial at every closed point. -/
theorem lisseSheaf_mixedRepresentation (x : GeometricPoint U.obj) (F : LAdicSheaf.{0,1} B U ℓ)
    (hl : F.IsLisse) (q : ℕ) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)
    (hm : LAdicSheaf.IsPointwiseMixedOfWeightLE B U ℓ f F q ι w)
    (hr : LAdicSheaf.IsIotaRealizable B U ℓ f F ι) :
    ∃ (r : ℕ) (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) ℚ_[ℓ]),
      Continuous ρ ∧ IsPointwiseMixedOfWeightLE f x q ι w ρ ∧ IsIotaRealizable f x ι ρ ∧
      ∀ y : closedPoints U.obj,
        (LAdicSheaf.rationalStalkFrobenius B U ℓ F y.val (finite_residueField f y.val y.property)).charpoly =
          (ρ (geometricFrobeniusFamily f x y)).val.charpoly := by
  obtain ⟨r, ρ, hρ, φ, ψ, N, h₁, h₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := B) (X := U) (x := x)
      (F := F) hl
  obtain ⟨F', hF'l, hF'tr⟩ := hr
  obtain ⟨r', ρ', hρ', φ', ψ', N', h₁', h₂'⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := B) (X := U) (x := x)
      (F := F') hF'l
  have hcp : ∀ (G : LAdicSheaf.{0, 1} B U ℓ) {s : ℕ}
      (σ : EtaleFundamentalGroup U.obj x →* GL (Fin s) ℚ_[ℓ]) (hσ : Continuous σ)
      (α : G ⟶ LAdicSheaf.representationSheaf B U x σ hσ)
      (β : LAdicSheaf.representationSheaf B U x σ hσ ⟶ G) (M : ℕ)
      (_ : α ≫ β = (ℓ ^ M) • 𝟙 _) (_ : β ≫ α = (ℓ ^ M) • 𝟙 _) (y : closedPoints U.obj),
      (LAdicSheaf.rationalStalkFrobenius B U ℓ G y.val
          (finite_residueField f y.val y.property)).charpoly =
        (σ (geometricFrobeniusFamily f x y)).val.charpoly := by
    intro G s σ hσ α β M hαβ hβα y
    have := finite_residueField f y.val y.property
    exact (LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B U ℓ α β M hαβ hβα
      (frobeniusPointHom U.obj y.val)).trans
      (charpoly_rationalStalkFrobenius_representationSheaf_eq B U x f σ hσ y)
  -- `ρ` is pointwise mixed and realizable
  have hmρ : Stacks.EtaleCohomology.IsPointwiseMixedOfWeightLE f x q ι w ρ := fun y z hz =>
    hm y z (by rw [hcp F ρ hρ φ ψ N h₁ h₂ y]; exact hz)
  have hrρ : Stacks.EtaleCohomology.IsIotaRealizable f x ι ρ := by
    refine ⟨r', ρ', hρ', fun y n => ?_⟩
    have h := (coeff_charpoly_mul_mem_range_ofReal_iff ι
      (LAdicSheaf.rationalStalkFrobenius B U ℓ F y.val (finite_residueField f y.val y.property))
      (LAdicSheaf.rationalStalkFrobenius B U ℓ F' y.val (finite_residueField f y.val y.property))).2
      (fun m hm => hF'tr y m hm) n
    rwa [hcp F ρ hρ φ ψ N h₁ h₂ y, hcp F' ρ' hρ' φ' ψ' N' h₁' h₂' y] at h
  exact ⟨r,ρ,hρ,hmρ,hrρ,hcp F ρ hρ φ ψ N h₁ h₂⟩

variable [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  [IsAffine U.obj]
  (j : CompactificationOf (Over.mk f)) (kbar : Type) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]
  [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
  (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)

include j kbar hcard in
/-- Isogenies from the lisse sheaf and its real companion to monodromy
representations preserve their rational stalk spectra at every closed point. -/
theorem curveStalk_weightMultiplicity (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj)
    (F : LAdicSheaf.{0,1} B U ℓ) (hl : F.IsLisse) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)
    (hm : LAdicSheaf.IsPointwiseMixedOfWeightLE B U ℓ f F (p^n) ι w)
    (hr : LAdicSheaf.IsIotaRealizable B U ℓ f F ι) (i : ℤ) :
    ∃ rank : ℕ, ∀ y : closedPoints U.obj,
      ((((LAdicSheaf.rationalStalkFrobenius B U ℓ F y.val (finite_residueField f y.val y.property)).charpoly.map ι).roots.filter
        (fun z ↦ ‖z‖ = ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f y.val : ℤ) * i : ℝ) / 2)))).card = rank := by
  obtain ⟨r,ρ,hρ,hmρ,hrρ,comparison⟩ := lisseSheaf_mixedRepresentation B U ℓ f x F hl (p^n) ι w hm hr
  obtain ⟨rank,multiplicity⟩ := curveFrobenius_weightMultiplicity B U ℓ f j kbar p n hcard hℓp x ρ hρ ι w hmρ hrρ i
  refine ⟨rank,fun y ↦ ?_⟩
  rw [comparison y]
  exact multiplicity y

end DimensionGrowth
