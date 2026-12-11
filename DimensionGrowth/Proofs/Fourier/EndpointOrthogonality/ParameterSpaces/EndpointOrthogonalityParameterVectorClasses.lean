/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryLineVectorClass
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineBinaryComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitParameterHigherSheaf
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitParameterHigherSheaf
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveParameterTateLine

/-! Natural top classes on a projective line over the whole parameter.
The comparison carries actual linear endomorphisms and coefficient
reductions to the corresponding maps of the higher direct image. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "C" X:arg => constantSheaf (Scheme.smallEtaleTopology X) Ab
local notation "A" N:arg => AddCommGrpCat.of N
local notation "R" a:arg => ZMod (2^a)

private def pullConstant {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (C Y) ⋙ arithmeticPullback f Ab ≅ (C X) := by
  have : RepresentablyFlat (etaleBaseChange f) := flat_of_preservesFiniteLimits _
  have : (etaleBaseChange f).Final := final_of_representablyFlat _
  exact (NatIso.ofComponents (F := C X) (G := (C Y) ⋙ arithmeticPullback f Ab)
    (fun M ↦ (arithmeticPullbackConstant Ab f M).symm)
    (fun u ↦ (etaleBaseChange f).sheafPullbackConstantSheafIso_inv_naturality Ab _ _ u)).symm

variable (K : Type) [Field K] [IsAlgClosed K] {S : Scheme.{0}} (g : S ⟶ Spec (.of K))
local notation "T" => standardLineProjectiveCompactification K
local notation "P" => pullback (T).p g
local notation "f" => pullback.fst (T).p g
local notation "q" => pullback.snd (T).p g
local notation "Habs" => (C (T).Xbar) ⋙ Sheaf.functorH.{0} (T).Xbar.smallEtaleTopology 2
local notation "Hrel" => (C (P)) ⋙ (abelianEtalePush (q)).rightDerived 2

/-- The absolute top group maps naturally, as a constant sheaf over the
parameter, to the relative projective-line top sheaf. -/
@[no_expose] def projectiveLineParameterClasses : (Habs) ⋙ (C S) ⟶ Hrel :=
  Functor.whiskerLeft (C (T).Xbar) (splitParameterHigherTransformation (T).p g 2) ≫
    Functor.whiskerRight (pullConstant (f)).hom ((abelianEtalePush (q)).rightDerived 2)

/-- The absolute-to-relative class map is invertible for every finite binary
coefficient group on every locally finite type parameter. -/
theorem projectiveLineParameterClasses_isIso [NeZero (2 : K)] [LocallyOfFiniteType g]
    (V : Ab) [Finite V] (a : ℕ) (ann : ∀ x : V, (2^a) • x = 0) :
    IsIso ((projectiveLineParameterClasses K g).app V) := by
  let admissible : ((2^a : ℕ) : K) ≠ 0 := by simp [NeZero.ne (2 : K)]
  let c := (C S).mapIso (projectiveTate_finiteTrace K V (2^a) admissible ann).symm
  let u := (projectiveLineParameterClasses K g).app V
  have eq : c.hom ≫ u = projectiveTate_parameterMap K g V (2^a) admissible ann := by
    unfold projectiveTate_parameterMap splitParameter_higherMap
    rfl
  have : IsIso (c.hom ≫ u) := by
    rw [eq]
    exact projectiveTate_isIsoOfBinaryBound K g (projectiveLine_binaryTopBound K g) V a ann
  exact IsIso.of_isIso_comp_left c.hom u

variable [NeZero (2 : K)] [LocallyOfFiniteType g]
local notation "vclass" a:arg N:arg => projectiveLineVectorClass K (NeZero.ne (2 : K)) a N

/-- A single generator at each binary precision identifies the entire relative
top sheaf with its finite coefficient module. -/
def projectiveLineParameterVectorIso (a : ℕ) (N : Type) [AddCommGroup N] [Module (R a) N] [Finite N] :
    (C S).obj (A N) ≅ (Hrel).obj (A N) := by
  have ann (x : A N) : (2^a) • x = 0 := by rw [← Nat.cast_smul_eq_nsmul (R a), ZMod.natCast_self, zero_smul]
  have := projectiveLineParameterClasses_isIso K g (A N) a ann
  let e := AddEquiv.ofBijective (vclass a N) (projectiveLineVectorClass_bijective K (NeZero.ne (2 : K)) a N)
  exact (C S).mapIso e.toAddCommGrpIso ≪≫ asIso ((projectiveLineParameterClasses K g).app (A N))

private theorem parameterVector_square (a b : ℕ) {N M : Type} [AddCommGroup N] [AddCommGroup M]
    [Module (R a) N] [Module (R b) M] [Finite N] [Finite M] (u : N →+ M)
    (w : ∀ x, (Habs).map (AddCommGrpCat.ofHom u) ((vclass a N) x) = (vclass b M) (u x)) :
    (C S).map (AddCommGrpCat.ofHom u) ≫ (projectiveLineParameterVectorIso K g b M).hom =
      (projectiveLineParameterVectorIso K g a N).hom ≫ (Hrel).map (AddCommGrpCat.ofHom u) := by
  let t := projectiveLineParameterClasses K g
  let h := AddCommGrpCat.ofHom u
  let v := AddCommGrpCat.ofHom (vclass a N)
  let z := AddCommGrpCat.ofHom (vclass b M)
  have sq : h ≫ z = v ≫ (Habs).map h := AddCommGrpCat.ext (fun x ↦ (w x).symm)
  have nt : (C S).map ((Habs).map h) ≫ t.app _ = t.app _ ≫ (Hrel).map h := t.naturality h
  change (C S).map h ≫ (C S).map z ≫ t.app _ = ((C S).map v ≫ t.app _) ≫ (Hrel).map h
  rw [← (C S).map_comp_assoc, sq, (C S).map_comp, Category.assoc, nt, Category.assoc]

/-- The relative identification commutes with every linear coefficient map. -/
theorem projectiveLineParameterVectorIso_linear (a : ℕ) {N M : Type} [AddCommGroup N] [AddCommGroup M]
    [Module (R a) N] [Module (R a) M] [Finite N] [Finite M] (u : N →ₗ[R a] M) :
    (C S).map (AddCommGrpCat.ofHom u.toAddMonoidHom) ≫ (projectiveLineParameterVectorIso K g a M).hom =
      (projectiveLineParameterVectorIso K g a N).hom ≫ (Hrel).map (AddCommGrpCat.ofHom u.toAddMonoidHom) :=
  parameterVector_square K g a a _ (projectiveLineVectorClass_map K (NeZero.ne (2 : K)) a u)

/-- The same relative identification commutes with semilinear reduction
from precision a+1 to a on the original parameter scheme. -/
theorem projectiveLineParameterVectorIso_reduce (a : ℕ) {N M : Type} [AddCommGroup N] [AddCommGroup M]
    [Module (R (a+1)) N] [Module (R a) M] [Finite N] [Finite M] (u : N →+ M)
    (linear : ∀ (c : R (a+1)) (x : N), u (c • x) = ZMod.castHom (pow_dvd_pow 2 a.le_succ) (R a) c • u x) :
    (C S).map (AddCommGrpCat.ofHom u) ≫ (projectiveLineParameterVectorIso K g a M).hom =
      (projectiveLineParameterVectorIso K g (a+1) N).hom ≫ (Hrel).map (AddCommGrpCat.ofHom u) :=
  parameterVector_square K g (a+1) a _ (projectiveLineVectorClass_reduce K (NeZero.ne (2 : K)) a u linear)

end DimensionGrowth.EndpointOrthogonality
