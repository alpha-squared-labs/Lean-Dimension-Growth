/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalCoverRing
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Estimates.WeilTrivializingCoverLisse
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseGeometricInputs
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTwistCharacter
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget

/-! The universal cover, its degree and its restriction to the smooth
parameter open in Deligne (8.10). All changes of base use the original
finite Artin–Schreier coefficient sheaf. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
open DimensionGrowth.PhasePair DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] hasSheafify_etaleModules_fourierKernel
section Cover
variable (k : Type) [Field k] [Fintype k]
/-- The cover has constant scheme-theoretic degree equal to the size of the field. -/
theorem artinSchreierCoverRank (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (f : R) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (coverHom k R f) (Fintype.card k) :=
  (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module _ _ _).2
    (Module.isFiniteLocallyFreeOfRank_of_basis (ArtinSchreierTwist.finiteEtale_fibre k R f).2.some)
variable (n d : ℕ)
local notation "A" => Poly (CoeffRing k n d) n
local notation "F" => universalPhase k n d
local notation "D" => Stacks.ArtinSchreier.Ring k (F)
local notation "e" => coverHom k (A) (F)
local instance : ConnectedSpace (Spec (.of (A))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (A)))
variable (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (x : GeometricPoint (Spec (.of (Poly (CoeffRing k n d) n))))
local notation "G" => phaseLevelSheaf Λ ψ B (familyTotal_size k n d B) x (F)
local notation "M" => ModuleCat.of Λ (ULift.{1} Λ)
/-- The tautological Artin–Schreier root trivializes the original phase layer. -/
def familyPhaseTrivialOnCover : (etaleModuleInverseImage.{0,0} Λ (e)).obj (G) ≅
    (constantSheaf (Spec (.of (D))).smallEtaleTopology (ModuleCat.{1} Λ)).obj (M) := by
  let E := universalCoverRingEquiv k n d
  have : IsDomain (D) := E.injective.isDomain E.toRingHom
  have : ConnectedSpace (Spec (.of (D))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (D)))
  have size := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (e) (familyTotal_size k n d B)
  let φ : A →ₐ[k] D := IsScalarTower.toAlgHom k (A) (D)
  have root := root_pow_card k (F)
  exact (nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_constantSheaf_of_basePoint
    (k := k) («A» := (A)) (Λ := Λ) (ψ := ψ) (B := B) (hX := familyTotal_size k n d B)
    (φ := φ) (hX' := size) («e» := 𝟙 _) (c := AdjoinRoot.root (poly k (F)))
    (by change algebraMap (A) (D) (F) = _; rw [root]; ring) (Category.id_comp _).symm
    (fibreLift (k := k) (F) x)).some

end Cover

section ParameterOpen
variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "S" => (parameterOpen k m d).toScheme
local notation "R" => CoeffRing k (m+1) (d+1)
local notation "T" => Poly (R) (m+1)
local notation "π" => Spec.algebraMap (R) (T)
local notation "u" => (parameterOpen k m d).ι
local notation "a" => pullback.fst (π) (u)
local notation "p" => pullback.snd (π) (u)
local notation "v" => coverHom k (T) (universalPhase k (m+1) (d+1))
local notation "b" => pullback.fst (v) (a)
local notation "c" => pullback.snd (v) (a)
/-- The Artin–Schreier cover over the smooth parameter open. -/
abbrev universalOpenCoverFamily := (c) ≫ (p)
local instance : LocallyOfFiniteType (π) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : ConnectedSpace (Spec (.of (T))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (T)))
variable (N : ℕ) [NeZero N] (invert : N.Coprime (ringChar k)) (unit : (Fintype.card k).Coprime N)
  (χ : AddChar k (ZMod N)) (B : BigEtaleSite.{0}) (x : GeometricPoint (Spec (.of (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap (CoeffRing k (m+1) (d+1)) (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
local notation "G₀" => phaseLevelSheaf (ZMod N) χ B (familyTotal_size k (m+1) (d+1) B) x (universalPhase k (m+1) (d+1))
include invert unit
/-- A boundary decomposition for this one explicit family suffices for every
character and every cohomological degree with the indicated coefficients. -/
theorem openCompactLisseOfCoverStrata (strata : SmoothProperStrata (S) (universalOpenCoverFamily k m d)) (i : ℤ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N) (S).smallEtaleTopology
      (openCompactImage k m d (ZMod N) χ B x jc i) := by
  let Λ₀ := ZMod N
  let M₀ := ModuleCat.of Λ₀ (ULift.{1} Λ₀)
  have : IsNoetherian (S) := { __ := LocallyOfFiniteType.isLocallyNoetherian (u) }
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (v) (Fintype.card k) := artinSchreierCoverRank k _ _
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (c) (Fintype.card k) :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback (v) (a))
  let sq := IsPullback.of_hasPullback (π) (u)
  let h := pullback.condition (f := (v)) (g := (a))
  let change := (etaleModuleInverseImageCompIso Λ₀ (c) (a)).app (G₀)
  let cover := (etaleModuleInverseImageCompIso Λ₀ (b) (v)).app (G₀)
  let loc := familyPhaseTrivialOnCover k (m+1) (d+1) Λ₀ χ B x
  let trivial := change.symm ≪≫ eqToIso (congrArg (fun w ↦ (etaleModuleInverseImage.{0,0} Λ₀ w).obj (G₀)) h.symm) ≪≫
    cover ≪≫ (etaleModuleInverseImage.{0,0} Λ₀ (b)).mapIso loc ≪≫ (etaleModuleInverseImageConstantIso.{0,0} Λ₀ (b)).app M₀
  let P : ObjectProperty (EtaleModules.{0,0} Λ₀ (S)) :=
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} (S).smallEtaleTopology Λ₀
  refine P.prop_of_iso (relativeCompactBaseChangeIso Λ₀ jc sq (G₀) i) ?_
  exact compactLisseOfTrivializingCover k ((u) ≫ Spec.algebraMap k (R)) N invert M₀
    ((ModuleCat.isFG_iff _).2 (Module.Finite.equiv (ULift.moduleEquiv.symm : Λ₀ ≃ₗ[Λ₀] ULift.{1} Λ₀)))
    (p) (jc.baseChange sq) (c) (Fintype.card k) unit _ trivial strata i
end ParameterOpen
end DimensionGrowth.WeilDeformation
