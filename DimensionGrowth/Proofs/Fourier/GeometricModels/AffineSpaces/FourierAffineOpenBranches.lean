/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveDisjointBranches
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCurveCharacter

/-! Disjoint affine charts of a common constructible domain compute the
compact groups of the original phase in every degree at least two. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K k R : Type} [Field K] [IsAlgClosed K] [Field k] [Fintype k] [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra k R] {J : Type} [Finite J]
    (A : J → Type) [∀ t, CommRing (A t)] [∀ t, Nontrivial (A t)] [∀ t, Algebra R (A t)]
    [∀ t, Algebra k (A t)] [∀ t, Algebra K (A t)] [∀ t, IsScalarTower K R (A t)] [∀ t, IsScalarTower k R (A t)]
    {V : Scheme.{0}} (w : V ⟶ Spec (.of R))
    (M : TauCeti.Compactification (w ≫ Spec.algebraMap K R))
local notation "b" t:arg => Spec.algebraMap R (A t)
variable (v : ∀ t, Spec (.of (A t)) ⟶ V) [∀ t, IsOpenImmersion (v t)]
    (over : ∀ t, v t ≫ w = Spec.algebraMap R (A t))
    (disj : Pairwise fun t s ↦ Disjoint (Set.range (v t)) (Set.range (v s)))
    (small : (⋃ t, Set.range (v t))ᶜ.Finite)

include over disj small in
/-- The branch compactifications are the scheme-theoretic closures in the
given proper model. They work simultaneously for all coefficient characters. -/
theorem fourierAffineOpen_branchCoordinates :
    ∃ N : ∀ t, TauCeti.Compactification (Spec.algebraMap K (A t)),
      ∀ (r : R) (L : Type) [CommRing L] (ψ : AddChar k L) (d : ℕ),
        Nonempty (compactCohomology M.j ((arithmeticPullback w (ModuleCat.{0} L)).obj
          (characterSheaf r (finiteEtale_fibre k R r).1 ψ)) (d+2) ≃+
        ∀ t, compactCohomology (N t).j (characterSheaf (algebraMap R (A t) r)
          (finiteEtale_fibre k (A t) (algebraMap R (A t) r)).1 ψ) (d+2)) := by
  let c (t) := v t ≫ M.j
  have : IsLocallyNoetherian M.Xbar := LocallyOfFiniteType.isLocallyNoetherian M.p
  have : IsNoetherian M.Xbar := { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace M.p }
  have qc (t) : QuasiCompact (c t) := by
    have : IsNoetherian (Spec (.of (A t))) := {
      toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (c t) }
    infer_instance
  have fac (t) : (c t).toImage ≫ ((c t).imageι ≫ M.p) = Spec.algebraMap K (A t) := by
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    dsimp only [c]
    rw [Category.assoc,M.obj.ι_π,← Category.assoc,over,← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply K R (A t) x).symm
  let N (t) := TauCeti.Compactification.ofHom (c t).toImage ((c t).imageι ≫ M.p) (fac t)
  refine ⟨N,?_⟩
  intro r L _ ψ d
  let F := characterSheaf r (finiteEtale_fibre k R r).1 ψ
  let G := (arithmeticPullback w (ModuleCat.{0} L)).obj F
  let D := compactCohomology_branchClosures (v := v) (disj := disj) (small := small) (j := M.j) (p := M.p) G d
  refine ⟨D.trans (AddEquiv.piCongrRight fun t ↦ ?_)⟩
  let pb (f : Spec (.of (A t)) ⟶ Spec (.of R)) := (arithmeticPullback f (ModuleCat.{0} L)).obj F
  let e := (arithmeticPullbackComp (ModuleCat.{0} L) (v t) w).symm.app F ≪≫
    eqToIso (congrArg pb (over t)) ≪≫ EndpointOrthogonality.characterPullback ψ (algebraMap R (A t))
      (fun x ↦ (IsScalarTower.algebraMap_apply k R (A t) x).symm) r (algebraMap R (A t) r) rfl
  let H := extensionByZero (N t).j L ⋙ sheafCompose (N t).Xbar.smallEtaleTopology
    (forget₂ (ModuleCat.{0} L) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ (d+2)
  exact (H.mapIso e).addCommGroupIsoToAddEquiv

end DimensionGrowth
