/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddleExtensionBoundary
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleLisseSpecialization
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback

/-! The effect of removing additional unramified points from the open of a
local system. The coefficient field, the original compactification and both
compact cohomology groups are kept fixed in the localization sequence. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U W X : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] (v : W ⟶ X) [IsOpenImmersion v]
    {K S I : Type} [Field K] [IsAlgClosed K] [Field S] [Finite S] [Fintype I]
    (p : I → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range (u ≫ v) ↔ ∃ i, p i default = x)
local notation "ModS" => ModuleCat.{0} S

omit [Finite S] in
/-- A fixed-rank local system has that fibre at every small-site point. -/
theorem locallyConstantModel_point (L : Sheaf W.smallEtaleTopology ModS) (M : ModS)
    (lisse : L.IsLocallyConstantIn W.smallEtaleTopology (fun E ↦ Nonempty (E ≅ M)))
    (Φ : GrothendieckTopology.Point.{0} W.smallEtaleTopology) : Nonempty (Φ.sheafFiber.obj L ≅ M) := by
  let P := fun E : ModS ↦ Nonempty (E ≅ M)
  obtain ⟨t⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
  obtain ⟨B,g,mem,b,_⟩ := Φ.jointly_surjective _ ((L.isLocallyConstantIn_iff P).mp lisse t.obj) t.val
  obtain ⟨N,⟨h⟩,⟨e⟩⟩ := (L.locallyConstantSieve_apply P g).mp mem
  exact ⟨(EtaleSpecialization.trivializationGerm e Φ b).symm ≪≫ h⟩

include distinct boundary in
/-- First compact rank after removing interior points, measured through the
cardinality of the stalks of the original coefficient sheaf. -/
theorem unramifiedPunctures_firstRank_of_stalkCard (L : Sheaf W.smallEtaleTopology ModS) (r : ℕ)
    (stalk : ∀ t : Spec (.of K) ⟶ W,
      Nat.card (((Scheme.pointSmallEtale t).sheafFiber (A:=ModS)).obj L)=Nat.card S^r)
    (zero : Subsingleton (compactCohomology v L 0)) (finite : Finite (compactCohomology v L 1)) :
    finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj ((arithmeticPullback u ModS).obj L)) =
      (Finset.univ.filter (fun i ↦ p i default ∈ Set.range v)).card * r +
        finrank S ((fourierCompactModuleFunctor v S 1).obj L) := by
  classical
  let G := (extensionByZero v S).obj L
  let V (i : I) := ((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModS)).obj G
  let H := extensionByZero (u ≫ v) S ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ ModS AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 1
  let e := H.mapIso (sharedOpen_restrictExtension u v L)
  let A := (fourierCompactModuleFunctor (u ≫ v) S 1).obj ((arithmeticPullback u ModS).obj L)
  let B := (fourierCompactModuleFunctor v S 1).obj L
  have hi (i : I) : Nat.card (V i) = if p i default ∈ Set.range v then (Nat.card S)^r else 1 := by
    split_ifs with mem
    · have range : Set.range (p i).base ⊆ Set.range v.base := by
        rintro _ ⟨x,rfl⟩
        exact Subsingleton.elim x default ▸ mem
      let t := IsOpenImmersion.lift v (p i) range
      have eq : t ≫ v = p i := IsOpenImmersion.lift_fac ..
      change Nat.card (((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModS)).obj G) = _
      rw [←eq]
      exact (Nat.card_congr ((extensionByZero_interiorStalk v t).app L).toLinearEquiv.toEquiv).trans (stalk t)
    · have : Subsingleton (V i) := ModuleCat.isZero_iff_subsingleton.mp (extensionByZero_geometricBoundary v L (p i) mem)
      exact Nat.card_of_subsingleton 0
  let m := (Finset.univ.filter (fun i ↦ p i default∈Set.range v)).card
  have card : Nat.card A = (Nat.card S^r)^m * Nat.card B := calc
    _ = _ := Nat.card_congr e.addCommGroupIsoToAddEquiv.symm.toEquiv
    _ = _ := finitePuncture_firstCard (u ≫ v) p G distinct boundary zero
    _ = _ := by
      rw [Nat.card_pi]
      change (∏ i,Nat.card (V i)) * Nat.card B = _
      simp only [hi,Finset.prod_ite,Finset.prod_const,one_pow,mul_one,m]
  have : Finite B := finite
  have : Finite A := Nat.finite_of_card_ne_zero (card ▸ mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne')) Nat.card_pos.ne')
  let := Fintype.ofFinite S
  apply Nat.pow_right_injective (show 1<Nat.card S by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α:=S))
  change Nat.card S^finrank S A = Nat.card S^(m*r+finrank S B)
  rw [←Module.natCard_eq_pow_finrank (K:=S) (V:=A),card,pow_add,Nat.mul_comm m, pow_mul,
    ←Module.natCard_eq_pow_finrank (K:=S) (V:=B)]


include distinct boundary in
/-- Deleting unramified points adds the rank of the lisse sheaf for each new
puncture to its actual first compact Betti number. The old first group may
be nonzero. -/
theorem unramifiedPunctures_firstRank (L : Sheaf W.smallEtaleTopology ModS) (M : ModS)
    [Finite M] (lisse : L.IsLocallyConstantIn W.smallEtaleTopology (fun E ↦ Nonempty (E ≅ M)))
    (zero : Subsingleton (compactCohomology v L 0)) (finite : Finite (compactCohomology v L 1)) :
    finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj ((arithmeticPullback u ModS).obj L)) =
      (Finset.univ.filter (fun i ↦ p i default ∈ Set.range v)).card * finrank S M +
        finrank S ((fourierCompactModuleFunctor v S 1).obj L) := by
  let := Fintype.ofFinite S
  exact unramifiedPunctures_firstRank_of_stalkCard u v p distinct boundary L (finrank S M)
    (fun t ↦ (Nat.card_congr (locallyConstantModel_point L M lisse (Scheme.pointSmallEtale t)).some.toLinearEquiv.toEquiv).trans
      (Module.natCard_eq_pow_finrank (K:=S) (V:=M))) zero finite

include distinct boundary in
/-- On enlarging the puncture set, the tame Euler term changes by its
rank times the number of new points, and the same conductor correction
works for the smaller open. Both sides use actual compact cohomology. -/
theorem unramifiedPunctures_firstRankFormula (L : Sheaf W.smallEtaleTopology ModS) (M : ModS)
    [Finite M] (lisse : L.IsLocallyConstantIn W.smallEtaleTopology (fun E ↦ Nonempty (E ≅ M)))
    (zero : Subsingleton (compactCohomology v L 0)) (finite : Finite (compactCohomology v L 1))
    (c : ℝ) (old :
      (finrank S ((fourierCompactModuleFunctor v S 1).obj L) : ℝ) =
        (finrank S M:ℝ)*(((Finset.univ.filter fun i ↦ p i default ∉ Set.range v).card:ℝ)-2)+c) :
    (finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj ((arithmeticPullback u ModS).obj L)):ℝ) =
      (finrank S M:ℝ)*((Fintype.card I:ℝ)-2)+c := by
  classical
  have eq := unramifiedPunctures_firstRank u v p distinct boundary L M lisse zero finite
  have partition := Finset.card_filter_add_card_filter_not
    (fun i ↦ p i default ∈ Set.range v) (s:=Finset.univ)
  rw [Finset.card_univ] at partition
  rw [eq,Nat.cast_add,Nat.cast_mul,old,←partition,Nat.cast_add]
  ring

end DimensionGrowth.Fourier
