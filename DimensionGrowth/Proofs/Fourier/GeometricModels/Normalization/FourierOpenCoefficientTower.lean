/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenDomainComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleAffineStrata
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankInputs
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant

/-! On an open in the geometric closure, the original constructible phase
diagram is extension by zero of the regular character diagram. The
comparison includes the transition maps on a possibly nonaffine open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections EtaleLinearHom EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k

namespace Fourier
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "X" => Spec (.of A)
local notation "T" => fourierIntegralLevelDiagram (k := k) r

private def regularAtPoint {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ (X)) (a : ℕ) :
    (Scheme.pointSmallEtale p).sheafFiber.obj ((T).obj (op a)) ≅ regularLevelModule k a := by
  apply Nonempty.some
  obtain ⟨φ,hφ⟩ := Spec.map_surjective p
  let f : A →+* Ω := φ.hom
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let F := levelSheaf r (finiteEtale_fibre k A r).1 a
  let e := characterStalkEvaluation r (finiteEtale_fibre k A r).1 (universal k (ZMod (2^a))) f (fun _ ↦ rfl) ⟨z,hz⟩
  let R := ModuleCat.restrictScalars.{0} (modPow k a)
  exact ⟨((Scheme.pointSmallEtale p).sheafFiberCompIso R).app F ≪≫
    R.mapIso ((pointStalkOfEq hφ F).symm ≪≫ e.toModuleIso)⟩

variable {U : Scheme.{0}} [IsNoetherian U] (w : U ⟶ Spec (.of A))
local notation "pb" R:arg => arithmeticPullback w (ModuleCat.{0} R)
local notation "G" => (T) ⋙ (pb (Λ))

/-- A regular phase diagram pulled back to any Noetherian scheme is
determined, up to a compatible isomorphism, by its levels and surjective
successor maps. -/
@[no_expose] def regularPullbackTowerIso (F : ℕᵒᵖ ⥤ ModSheaf U (Λ))
    (epi : ∀ a : ℕ, Epi (F.map (homOfLE a.le_succ).op))
    (levels : ∀ a : ℕ, Nonempty (F.obj (op a) ≅ (G).obj (op a))) : F ≅ (G) := by
  let coords (x : U) (a : ℕ) := (arithmeticPullbackStalk w (ModuleCat.{0} (Λ)) (geometricPoint x)).app ((T).obj (op a)) ≪≫
    regularAtPoint (k := k) r (geometricPoint x ≫ w) a
  have regularG (a : ℕ) : HasRegularStalks (k := k) a ((G).obj (op a)) := fun x ↦ ⟨coords x a⟩
  have regularF (a : ℕ) : HasRegularStalks (k := k) a (F.obj (op a)) := fun x ↦
    ⟨(geometricStalks U (Λ) x).mapIso (levels a).some ≪≫ coords x a⟩
  apply scalarQuotientTowerIso F (G) (fun a ↦ 2^a)
  · exact fun a ↦ regularSheaf_scalarQuotient _ a (regularF (a+1)) (regularF a)
  · intro a
    have := phaseLevel_successor_epi (k := k) r a
    have : (pb (Λ)).IsLeftAdjoint := ((etaleBaseChange w).sheafAdjunctionContinuous
      (ModuleCat.{0} (Λ)) (X).smallEtaleTopology U.smallEtaleTopology).isLeftAdjoint
    exact regularSheaf_scalarQuotient ((pb (Λ)).map ((T).map (homOfLE a.le_succ).op)) a (regularG (a+1)) (regularG a)
  · intro a
    let q := modPow k a
    let H := levelSheaf r (finiteEtale_fibre k A r).1 a
    let V := (pb (Level k a)).obj H
    let c : (G).obj (op a) ≅ (restrictCoeff U q).obj V := (pullbackRestrictCoefficients w q).app H
    have : Finite ↑(regularLevelModule k a) := finite_level k a
    have rank (x : U) : Finite ↑((geometricStalks U (Λ) x).obj (F.obj (op a))) :=
      Finite.of_equiv _ (regularF a x).some.symm.toLinearEquiv.toEquiv
    have finiteV (x : U) : Finite ↑((geometricStalks U (Λ) x).obj ((restrictCoeff U q).obj V)) :=
      Finite.of_equiv _ (((geometricStalks U (Λ) x).mapIso c.symm) ≪≫ coords x a).symm.toLinearEquiv.toEquiv
    have : Finite (F.obj (op a) ⟶ (restrictCoeff U q).obj V) :=
      finiteHom_toRestrictedLocalSystem q _ V (arithmeticPullback_locallyConstant _ w H
        (characterSheaf_isLocallyLine r (finiteEtale_fibre k A r).1 (universal k (ZMod (2^a)))))
        (fun x ↦ rank x.val) (fun x ↦ finiteV x.val)
    exact Finite.of_injective (fun e : F.obj (op a) ≅ (G).obj (op a) ↦ e.hom ≫ c.hom)
      (fun a b eq ↦ Iso.ext ((cancel_mono c.hom).mp eq))
  · exact levels

end Fourier

namespace ConstructiblePhaseModel
variable {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v)
local notation "A" => fourierComponentRing S
local notation "X" => Spec (.of (A))
variable [Nontrivial (fourierComponentRing S)] [Algebra k (fourierComponentRing S)]
local notation "T" => fourierIntegralLevelDiagram (k := k) M.phase

/-- On every retained Noetherian open the cut and original phase diagrams
agree simultaneously at all finite levels. -/
@[no_expose] def cut_openRestrictionTower {U : Scheme.{0}} [IsNoetherian U] (j : U ⟶ (X)) [IsOpenImmersion j]
    (inside : Set.range j ⊆ M.locus) :
    ((T) ⋙ M.cut) ⋙ etaleModuleOpenRestriction j (Λ) ≅ (T) ⋙ etaleModuleOpenRestriction j (Λ) := by
  let e := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) j
  let F := (T) ⋙ M.cut
  refine (Functor.isoWhiskerLeft F e).symm ≪≫ ?_ ≪≫ Functor.isoWhiskerLeft (T) e
  apply Fourier.regularPullbackTowerIso
  · intro a
    have := M.cut_regularReduction_epi a
    let pb := arithmeticPullback j (ModuleCat.{0} (Λ))
    have : pb.IsLeftAdjoint := ((etaleBaseChange j).sheafAdjunctionContinuous
      (ModuleCat.{0} (Λ)) (X).smallEtaleTopology U.smallEtaleTopology).isLeftAdjoint
    exact inferInstanceAs (Epi (pb.map (F.map (homOfLE a.le_succ).op)))
  · exact fun a ↦ M.cut_restriction j inside ((T).obj (op a))

/-- Extension by zero of the ordinary restricted diagram recovers the
entire cut diagram on an open locus in its closure. -/
@[no_expose] def cut_openTower (h : IsOpen M.locus) :
    (T) ⋙ M.cut ≅ ((T) ⋙ etaleModuleOpenRestriction M.interiorOpen.ι (Λ)) ⋙ extensionByZero M.interiorOpen.ι (Λ) := by
  let j := M.interiorOpen.ι
  have : TopologicalSpace.NoetherianSpace M.interiorOpen.toScheme := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian M.interiorOpen.toScheme := { __ := LocallyOfFiniteType.isLocallyNoetherian j }
  let R := etaleModuleOpenRestriction j (Λ)
  let J := extensionByZero j (Λ)
  have inside : Set.range j ⊆ M.locus := by rw [Scheme.Opens.range_ι]; exact interior_subset
  exact Functor.isoWhiskerLeft (T) (M.cut_openCounit h).symm ≪≫
    (Functor.associator (T) M.cut (R ⋙ J)).symm ≪≫ (Functor.associator ((T) ⋙ M.cut) R J).symm ≪≫
    Functor.isoWhiskerRight (M.cut_openRestrictionTower j inside) J

/-- The finite compact cohomology diagrams agree in each degree for the
same ambient compactification. -/
@[no_expose] def cut_openCompactDiagram (h : IsOpen M.locus) {Y : Scheme.{0}} (j : (X) ⟶ Y)
    [IsOpenImmersion j] (i : ℕ) :
    (T) ⋙ M.cut ⋙ fourierCompactModuleFunctor j (Λ) i ≅
      (T) ⋙ etaleModuleOpenRestriction M.interiorOpen.ι (Λ) ⋙ fourierCompactModuleFunctor (M.interiorOpen.ι ≫ j) (Λ) i := by
  let R := etaleModuleOpenRestriction M.interiorOpen.ι (Λ)
  let H := fourierModuleCohomologyFunctor Y (Λ) i
  let comp := Functor.isoWhiskerRight (compactOpenExtensionComp M.interiorOpen.ι j (Λ)) H
  exact Functor.isoWhiskerRight (M.cut_openTower h) (fourierCompactModuleFunctor j (Λ) i) ≪≫
    Functor.isoWhiskerLeft ((T) ⋙ R) comp

open EllipticArtinSchreier FourierConstructibleCurve MvPolynomial

/-- Compact cohomology directly on the open phase locus, with the
original reductions and the prescribed specialization of the limit. -/
def openPhaseModule (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  letI : Nontrivial (fourierComponentRing S) := (evaluation S
    ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  letI := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
  let C := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base
  let R := etaleModuleOpenRestriction M.interiorOpen.ι (Integral k)
  let H := fourierCompactModuleFunctor (M.interiorOpen.ι ≫ C.j) (Integral k) i
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (fourierIntegralLevelDiagram (k := k) M.phase ⋙ R ⋙ H))

/-- The actual compact module used in the common realization is the
specialized compact module of the open locus. -/
@[no_expose] def compactModule_openIso (h : IsOpen M.locus) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (i : ℕ) : M.compactModule odd ι ψ i ≅ M.openPhaseModule odd ι ψ i := by
  letI : Nontrivial (fourierComponentRing S) := (evaluation S
    ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  letI := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
  let C := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base
  exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso (HasLimit.isoOfNatIso (M.cut_openCompactDiagram h C.j i))

end ConstructiblePhaseModel

end DimensionGrowth
