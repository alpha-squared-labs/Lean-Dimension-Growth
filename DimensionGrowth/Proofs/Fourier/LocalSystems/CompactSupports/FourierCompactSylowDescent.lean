/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualDerivedTorsor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PrimeToEllConnectedCover
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Rank-one dévissage and odd-degree trace for relative compact cohomology
of binary local systems. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime] {U S : Scheme.{0}}
local notation "A" T:arg => EtaleModules.{0,0} (ZMod ℓ) T
local notation "C" T:arg => DerivedCategory.Plus (A T)
local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor (A S) n
local notation "sing" => DerivedCategory.Plus.singleFunctor (A U) 0
local notation "L" => IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology

/-- A finite flag with constant rank-one quotients transfers local constancy
in all output degrees through any triangulated functor on bounded-below complexes. -/
theorem compactLisse_of_constantRankOneFlag (F : (C U) ⥤ (C S)) [F.CommShift ℤ] [F.IsTriangulated]
    (on : ∀ i : ℤ, L ((H i).obj (F.obj ((sing).obj (constantZMod.{0} ℓ U)))))
    (G : A U) (Z : RelSeries (ConstantRankOneStep.{0} ℓ G))
    (zero : IsZero (Subobject.underlying.obj Z.head)) (last : IsIso Z.last.arrow) :
    ∀ i : ℤ, L ((H i).obj (F.obj ((sing).obj G))) := by
  let P : ObjectProperty (A S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (ZMod ℓ)
  have : P.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  let W := DerivedCategoryB.derivedCategoryB P
  have : W.IsTriangulated := DerivedCategoryB.derivedCategoryB_isTriangulated P
    (WeakSerre.isWeakSerre_of_isWeakSerreClass P)
  have : W.IsClosedUnderIsomorphisms := DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms P
    (WeakSerre.isWeakSerre_of_isWeakSerreClass P)
  let D := F ⋙ DerivedCategory.Plus.ι
  let Q := W.inverseImage D
  have each (a : Fin (Z.length+1)) : Q ((sing).obj (Subobject.underlying.obj (Z a))) := by
    induction a using Fin.induction with
    | zero => exact W.prop_of_isZero (D.map_isZero ((sing).map_isZero zero))
    | succ a ih =>
      obtain ⟨h,⟨e⟩⟩ := Z.step a
      let u := Subobject.ofLE _ _ h
      let t := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
      have ex : t.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
      let T := Stacks.Cohomology.BaseChange.singleTrianglePlus ex
      exact Q.ext_of_isTriangulatedClosed₂ T (Stacks.DerivedIndexing.singleTrianglePlus_distinguished ex)
        ih (Q.prop_of_iso ((sing).mapIso e.symm) on)
  exact Q.prop_of_iso ((sing).mapIso (asIso Z.last.arrow)) (each (Fin.last _))

variable [ConnectedSpace U] [CompactSpace S] [QuasiSeparatedSpace S]
    (f : U ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f))

/-- On a connected source, a finite binary local system has lisse relative
compact images in all degrees if the constant sheaf does on the connected
odd-degree covers of that source. A cover may use its own compactification. -/
theorem residualCompactLisse_of_connectedOddCovers (G : EtaleModules.{0,0} (ZMod 2) U)
    (loc : IsFiniteTypeLocallyConstant (ZMod 2) U.smallEtaleTopology G)
    (on : ∀ (T : Scheme.{0}) (v : T ⟶ U) [IsFinite v] [Etale v] [ConnectedSpace T]
      (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ 2 ∣ d →
      ∃ J : CompactificationOf (Over.mk (v ≫ f)), ∀ i : ℤ,
        IsFiniteTypeLocallyConstant (ZMod 2) S.smallEtaleTopology
          (PhasePair.relativeCompactCohomology (ZMod 2) (v ≫ f) J (constantZMod.{0} 2 T) i)) :
    ∀ i : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) S.smallEtaleTopology
      (PhasePair.relativeCompactCohomology (ZMod 2) f j G i) := by
  obtain ⟨T,v,d,fin,et,conn,rank,odd,Z,zero,last⟩ :=
    exists_connected_primeToEll_finiteEtale_relSeries_constantRankOneStep Nat.prime_two G loc
  obtain ⟨J,good⟩ := on T v d odd
  have unit : IsUnit (d : ZMod 2) := isUnit_iff_ne_zero.mpr (fun eq ↦ odd ((ZMod.natCast_eq_zero_iff d 2).mp eq))
  let D := derivedLowerShriek.{0,0} (v ≫ f) J (ZMod 2)
  have allDeg := compactLisse_of_constantRankOneFlag 2 D good _ Z zero last
  exact fun i ↦ residualCompactLisse_of_cover f j v d unit J G i (allDeg i)

end DimensionGrowth.Fourier
