/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyFiniteConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictlyHenselianStrictHenselization

/-! At the closed point of a strictly henselian local base, the same geometric
generic parameter works at every point of the special fibre. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] [StrictlyHenselianLocalRing A]
  {X U Z : Scheme.{0}} (B : BigEtaleSite.{0}) (hX : B.Contains X) (hT : B.Contains (Spec (.of A)))
  (f : X ⟶ Spec (.of A)) (i : Z ⟶ X) (η : GeometricPoint (Spec (.of A))) (v : U ⟶ η.source)
  (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j] (sq : IsPullback v j η.hom f)
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Z)
  (n : ℕ) [NeZero n]
local notation "xpt" => (algebraicallyClosedPoint s).map i
local notation "C" => (constantSheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod n))).obj (ModuleCat.of (ZMod n) (ZMod n))

include sq in
/-- The strict local comparison for a finite cyclic module over any scalar ring. -/
theorem traitMember_vanishingStalk_zero_of_cyclic {R : Type} [CommRing R] (N : ModuleCat.{0} R) [Finite N] (e : N ≃+ ZMod n)
    (closed : ((xpt).map f).LiesOver (closedPoint A))
    (acyclic : IsLocallyAcyclicAt B hX hT f (smallEtaleConstantZModComplex X n) (xpt))
    (q : ℤ) : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((vanishing j i ((constantSheaf _ (ModuleCat.{0} R)).obj N)).homology q)) := by
  let z := algebraicallyClosedPoint s
  let b := strictHenselizationToBase B _ hT ((z.map i).map f)
  have : IsIso b := isIso_strictHenselizationToBase_of_strictlyHenselian B A hT ((z.map i).map f) closed
  let t := η.map (inv b)
  have w : t.hom ≫ b = η.hom := by change (η.hom ≫ inv b) ≫ b = η.hom; simp
  have square : IsPullback v j (t.hom ≫ b) f := w.symm ▸ sq
  have van := vanishingStalk_zero_of_cyclic_localAcyclicity B hX hT f i z t v j square N n e acyclic q
  exact (geometricStalk_zero_iff_extension s (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) _).mpr van

include sq in
/-- The local acyclicity assertion on the actual family at an algebraic
closure of s suffices for vanishing at the project's separably closed stalk.
No choices of lifts of the generic parameter remain in the hypotheses. -/
theorem traitMember_vanishingStalk_zero
    (closed : ((xpt).map f).LiesOver (closedPoint A))
    (acyclic : IsLocallyAcyclicAt B hX hT f (smallEtaleConstantZModComplex X n) (xpt))
    (q : ℤ) : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((vanishing j i (C)).homology q)) :=
  traitMember_vanishingStalk_zero_of_cyclic B hX hT f i η v j sq s n (ModuleCat.of (ZMod n) (ZMod n)) (AddEquiv.refl _) closed acyclic q

end DimensionGrowth.EtaleNearbyCycles
