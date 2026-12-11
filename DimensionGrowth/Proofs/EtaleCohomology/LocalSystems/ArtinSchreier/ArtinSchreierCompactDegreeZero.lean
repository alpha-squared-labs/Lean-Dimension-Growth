/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierAdicStalk
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactDegreeZero

/-! Compactly supported degree zero at the actual additive-character
coefficient levels. The Artin–Schreier cover is a surjective étale
trivialization of the rank-one sheaf. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace DimensionGrowth.ArtinSchreierTwist
open EtaleCompactSections

attribute [local instance] sliceDense sliceSheafify

/-- Local bijectivity detects sheafification equivalences on each étale slice. -/
theorem sliceLocallyBijective {S : Scheme.{0}} (U : S.Etale) (Λ : Type) [CommRing Λ] :
    (S.smallEtaleTopology.over U).WEqualsLocallyBijective (ModuleCat.{0} Λ) := by
  let J := S.smallEtaleTopology
  have : ((sliceEquiv U).inverse.sheafPushforwardContinuous (ModuleCat Λ) U.left.smallEtaleTopology
      (J.over U)).IsEquivalence := ((sliceEquiv U).sheafCongr (J.over U) U.left.smallEtaleTopology
        (ModuleCat Λ)).isEquivalence_functor
  exact .transport _ U.left.smallEtaleTopology (sliceEquiv U).inverse
    (Functor.IsDenseSubsite.coverPreserving U.left.smallEtaleTopology _ _)

attribute [local instance] sliceLocallyBijective

/-- A constant sheaf restricted to an étale slice is the constant sheaf
on that slice. Both are sheafifications of the same constant presheaf. -/
def restrictConstant {S : Scheme.{0}} (U : S.Etale) {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) :
    (constantSheaf (S.smallEtaleTopology.over U) (ModuleCat.{0} Λ)).obj M ≅
      ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} Λ)).obj M).over U := by
  let J := S.smallEtaleTopology
  let Q := ((constantSheaf J (ModuleCat.{0} Λ)).obj M).over U
  let η := Sheaf.constToOver (Iso.refl Q)
  have : IsIso ((presheafToSheaf (J.over U) _).map η) :=
    (GrothendieckTopology.W_iff _ _).mp ((J.over U).W_of_isLocallyBijective η)
  exact asIso ((presheafToSheaf (J.over U) _).map η) ≪≫ asIso ((sheafificationAdjunction _ _).counit.app Q)

variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [CommRing Λ]

/-- The character sheaf is étale locally isomorphic to the free module of rank one,
uniformly in the coefficient ring and in the character. -/
theorem characterSheaf_isLocallyLine [Nontrivial A] (r : A) (et : Algebra.Etale A (Cover k r))
    (ψ : AddChar k Λ) : (characterSheaf r et ψ).IsLocallyConstantIn
      (Spec (.of A)).smallEtaleTopology (fun M : ModuleCat.{0} Λ ↦ Nonempty (M ≅ ModuleCat.of Λ Λ)) := by
  let F := characterSheaf r et ψ
  let U := siteObject k r et
  let T := baseObject (Spec (.of A))
  let J := (Spec (.of A)).smallEtaleTopology
  let P (M : ModuleCat.{0} Λ) := Nonempty (M ≅ ModuleCat.of Λ Λ)
  have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ f ↦ eq_toBase f)
  apply (F.isLocallyConstantIn_iff_of_isTerminal P hT).mpr
  apply (covering_iff _).mpr
  intro x
  obtain ⟨u,hu⟩ := cover_surjective r et x
  refine ⟨U,toBase U,u,(F.locallyConstantSieve_apply P _).mpr ⟨ModuleCat.of Λ Λ,?_,?_⟩,hu⟩
  · exact ⟨Iso.refl _⟩
  · exact ⟨(coverTrivialization r et ψ).symm ≪≫ restrictConstant U (ModuleCat.of Λ Λ)⟩

/-- In particular the character sheaf is finite lisse. -/
theorem characterSheaf_isLocallyConstant [Nontrivial A] (r : A) (et : Algebra.Etale A (Cover k r))
    (ψ : AddChar k Λ) : (characterSheaf r et ψ).IsLocallyConstantIn
      (Spec (.of A)).smallEtaleTopology (fun M : ModuleCat.{0} Λ ↦ Module.Finite Λ M) :=
  (characterSheaf_isLocallyLine r et ψ).mono fun _ ⟨e⟩ ↦ Module.Finite.equiv e.symm.toLinearEquiv

open FixedSquareEllipticOpen

/-- Any additive character of the original finite field, on the geometric
parameter line over an arbitrary coefficient extension, has zero H_c⁰. -/
theorem characterSheaf_compactDegreeZero {K : Type} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    (m d e : K) [Algebra k (FixedSquareEllipticOpen.Ring m d e)]
    (et : Algebra.Etale (FixedSquareEllipticOpen.Ring m d e) (Cover k (parameter m d e)))
    (ψ : AddChar k Λ) (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e))) :
    Subsingleton (Sheaf.H.{0} ((sheafCompose C.Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0})).obj ((extensionByZero C.j Λ).obj
      (characterSheaf (parameter m d e) et ψ))) 0) := by
  let : IsDomain (FixedSquareEllipticOpen.Ring m d e) := Localization.Away.isDomain (by
    intro h
    have deg := fixedSquareDiscriminant_degree m d e
    simp [h] at deg)
  exact FixedSquareEllipticOpen.compactDegreeZero m d e C _ (characterSheaf_isLocallyConstant _ et ψ)

open EllipticArtinSchreier

/-- The pencil's chosen lift of the original complex character has zero
compactly supported degree-zero cohomology. -/
theorem _root_.DimensionGrowth.FixedSquareEllipticOpen.additiveCharacterSheaf_compactDegreeZero
    [NeZero (2 : k)] [NeZero (3 : k)] (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e))) :
    Subsingleton (Sheaf.H.{0} ((sheafCompose C.Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} Coeff) AddCommGrpCat.{0})).obj ((extensionByZero C.j Coeff).obj
      (additiveCharacterSheaf m d e ι ψ))) 0) :=
  characterSheaf_compactDegreeZero m d e (characterCover_etale m d e).1 (twoAdicLift ι ψ) C

/-- The same additive-character cover after extending the parameter field;
the original cardinality `q = #k` is retained over `K`. -/
theorem parameterCover_etale_over (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra k K] [NeZero (2 : K)] [NeZero (3 : K)] (m d e : K) :
    Algebra.Etale (FixedSquareEllipticOpen.Ring m d e) (Cover k (parameter m d e)) := by
  let : IsDomain (FixedSquareEllipticOpen.Ring m d e) := Localization.Away.isDomain (by
    intro h
    have deg := fixedSquareDiscriminant_degree m d e
    simp [h] at deg)
  exact (finiteEtale_fibre k _ (parameter m d e)).1

open FiniteCoefficients in
/-- Each finite coefficient level of the original `k`-character cover,
including after replacing the parameter field by its algebraic closure,
has zero compactly supported cohomology in degree zero. -/
theorem _root_.DimensionGrowth.FixedSquareEllipticOpen.levelCharacterSheaf_compactDegreeZero
    (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K] [NeZero (2 : K)] [NeZero (3 : K)]
    (m d e : K) (n : ℕ) (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e))) :
    Subsingleton (Sheaf.H.{0} ((sheafCompose C.Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} (Level k n)) AddCommGrpCat.{0})).obj ((extensionByZero C.j (Level k n)).obj
      (levelSheaf (parameter m d e) (parameterCover_etale_over k m d e) n))) 0) :=
  characterSheaf_compactDegreeZero m d e (parameterCover_etale_over k m d e) (universal k (ZMod (2 ^ n))) C

end DimensionGrowth.ArtinSchreierTwist
