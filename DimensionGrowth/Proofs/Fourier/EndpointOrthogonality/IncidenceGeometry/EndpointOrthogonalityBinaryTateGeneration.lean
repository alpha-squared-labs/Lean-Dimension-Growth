/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryModuleBounds
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTateProperIso

/-! The single mod-two upper bound in each degree suffices on the whole
parameter scheme for every finite binary coefficient group. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {X S : Scheme.{0}} (p : X ⟶ S)
local notation "H" d:arg A:arg => ((abelianEtalePush p).rightDerived d).obj ((constantSheaf X.smallEtaleTopology Ab).obj A)

/-- A bound at just the binary precision on a conservative family of
geometric stalks of the original projective higher image. -/
def binaryHigherBound (d j : ℕ) : Prop := ∀ x : S,
  let V := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (H d (AddCommGrpCat.of (ZMod (2^1))))
  Finite V ∧ Nat.card V ≤ 2^j

private theorem points_exhaust {S : Scheme.{0}} :
    (⋃ x : S, Set.range (geometricPoint x)) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
  exact ⟨y,default,geometricPoint_image y⟩

/-- A trivial binary stalk implies vanishing of the full sheaf in that same
degree at every finite precision and every finite coefficient module. -/
theorem binaryHigher_off (d : ℕ) (base : binaryHigherBound p d 0)
    (A : Ab) [Finite A] (n : ℕ) (ann : ∀ x : A, (2^n) • x = 0) : IsZero (H d A) := by
  have pts := Scheme.isConservative_pointSmallEtale (fun x : S ↦ geometricPoint x) points_exhaust
  apply ((pts.jointlyReflectIsomorphisms Ab).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  let Φ := Scheme.pointSmallEtale (geometricPoint x)
  let V := Φ.sheafFiber.obj (H d A)
  have b := projectiveBinaryStalk_finiteModule p (geometricPoint x) d 0 (base x) A n ann
  have : Finite V := b.1
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr
    (Finite.card_le_one_iff_subsingleton.mp (show Nat.card V ≤ 1 by simpa using b.2))

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (g : S ⟶ Spec (.of K))
local notation "T" => standardLineProjectiveCompactification K
local notation "q" => pullback.snd (T).p g

/-- Having at most two classes in the one binary top stalk makes the actual
Tate map an isomorphism for every finite binary coefficient group on the
whole locally finite type parameter. -/
theorem projectiveTate_isIsoOfBinaryBound [LocallyOfFiniteType g]
    (base : binaryHigherBound (q) 2 1) (A : Ab) [Finite A] (n : ℕ) (ann : ∀ x : A, (2^n) • x = 0) :
    IsIso (projectiveTate_parameterMap K g A (2^n) (by simp [NeZero.ne (2:K)]) ann) := by
  let unit : ((2^n : ℕ) : K) ≠ 0 := by simp [NeZero.ne (2:K)]
  let u := projectiveTate_parameterMap K g A (2^n) unit ann
  have : Mono u := projectiveTate_parameterMap_mono K g A (2^n) unit ann
  have pts := Scheme.isConservative_pointSmallEtale (fun x : S ↦ geometricPoint x) points_exhaust
  apply ((pts.jointlyReflectIsomorphisms Ab).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let Φ := Scheme.pointSmallEtale (geometricPoint x)
  let e := (Φ.sheafFiberConstantSheafIso A).addCommGroupIsoToAddEquiv.toEquiv
  let v := Φ.sheafFiber.map u
  let V := Φ.sheafFiber.obj (((abelianEtalePush (q)).rightDerived 2).obj
    ((constantSheaf (pullback (T).p g).smallEtaleTopology Ab).obj A))
  have b := projectiveBinaryStalk_finiteModule (q) (geometricPoint x) 2 1 (base x) A n ann
  have : Finite V := b.1
  have : Finite (Φ.sheafFiber.obj ((constantSheaf S.smallEtaleTopology Ab).obj A) : Ab) := Finite.of_equiv A e.symm
  have inj := (AddCommGrpCat.mono_iff_injective v).mp inferInstance
  have rev : Nat.card V ≤ Nat.card (Φ.sheafFiber.obj ((constantSheaf S.smallEtaleTopology Ab).obj A) : Ab) := by
    rw [Nat.card_congr e]
    simpa using b.2
  obtain ⟨eqv⟩ := Finite.card_eq.mp (le_antisymm (Nat.card_le_card_of_injective v inj) rev)
  exact (ConcreteCategory.isIso_iff_bijective v).mpr ⟨inj,(Finite.injective_iff_surjective_of_equiv eqv).mp inj⟩

end DimensionGrowth.EndpointOrthogonality
