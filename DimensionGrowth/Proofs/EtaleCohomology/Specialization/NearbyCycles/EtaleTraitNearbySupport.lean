/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitCriticalSupport
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! SGA 7 I, Exposé I, Theorem 4.2(ii) in positive degrees, for binary
torsion on a flat family. A point closure on the closed member has its
full dimension on an affine neighbourhood of its image in the family. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Bound the dimension of a point closure on a scheme locally of finite
type over a field by the dimension of its image closure in any affine
chart of an ambient scheme in which it is closed. -/
theorem pointClosureDimension_le_affineChart {k : Type} [Field k] {Z X : Scheme.{0}}
    (h : Z ⟶ Spec (.of k)) [LocallyOfFiniteType h] (i : Z ⟶ X) [IsClosedImmersion i]
    {R : CommRingCat.{0}} (v : Spec R ⟶ X) [IsOpenImmersion v] (y : Z) (t : Spec R)
    (eq : v t = i y) : topologicalKrullDim (closure ({y} : Set Z)) ≤ ringKrullDim (R ⧸ t.asIdeal) := by
  let l := pullback.fst i v
  let b := pullback.snd i v
  obtain ⟨u, hu⟩ : y ∈ Set.range l := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨t, eq⟩
  have hb : b u = t := v.isOpenEmbedding.injective (by
    change (b ≫ v) u = v t
    rw [← pullback.condition, Scheme.Hom.comp_apply, hu, eq])
  have pre : l ⁻¹' closure {y} = closure {u} := by
    rw [l.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage l.continuous,
      ← hu, ← Set.image_singleton, l.isOpenEmbedding.injective.preimage_image]
  have maps : Set.MapsTo b ({u} : Set ↥(pullback i v : Scheme.{0})) ({t} : Set (Spec R)) := by simpa [Set.MapsTo] using hb
  calc
    topologicalKrullDim (closure ({y} : Set Z)) = topologicalKrullDim ↥(closure {y} ∩ Set.range l : Set Z) :=
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType h
        isIrreducible_singleton.closure isClosed_closure l.isOpenEmbedding.isOpen_range
        ⟨y, subset_closure rfl, u, hu⟩).symm
    _ = topologicalKrullDim (closure ({u} : Set ↥(pullback i v : Scheme.{0}))) := by
      rw [← l.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage, pre]
    _ ≤ topologicalKrullDim (closure ({t} : Set (Spec R))) :=
      (b.isClosedEmbedding.isEmbedding.restrict (maps.closure b.continuous)).isInducing.topologicalKrullDim_le
    _ = ringKrullDim (R ⧸ t.asIdeal) := affinePoint_closureDimension t

variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)]
variable {X U Z : Scheme.{0}} (f : X ⟶ Spec (.of D)) [LocallyOfFiniteType f] [Flat f]
  (η : U ⟶ Spec (.of (AlgebraicClosure (FractionRing D)))) (j : U ⟶ X)
  (sq : IsPullback η j (Spec.map (CommRingCat.ofHom
    ((algebraMap (FractionRing D) (AlgebraicClosure (FractionRing D))).comp (algebraMap D (FractionRing D))))) f)
  (i : Z ⟶ X) [IsClosedImmersion i]
variable {Λ : Type} [CommRing Λ] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p]
  (odd : p ≠ 2) (unit : IsUnit (p : Λ))
local notation "N" => ModuleCat.{0} Λ


include sq odd unit in
/-- For every positive q the original closed member satisfies dim supp R^q Ψ ≤ n−q.
The closed member can be nonaffine, and its chosen field of definition need
only make it locally of finite type. -/
theorem trait_nearby_supportDimLE {k : Type} [Field k] (h : Z ⟶ Spec (.of k)) [LocallyOfFiniteType h]
    (special : ∀ y : Z, f (i y) = closedPoint D)
    (F : Sheaf X.smallEtaleTopology (N)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (n q : ℕ) (dim : topologicalKrullDim U ≤ n) (pos : 0 < q) :
    supportDimLE ((nearby j i F).homology (q : ℤ)) ((n : ℤ) - q) := by
  intro y nonzero
  obtain ⟨R, v, _, t, k, val, pointDim, le⟩ :=
    trait_nearby_affinePointBound D f η j sq i odd unit special F a ann n q dim pos y nonzero
  exact ⟨k, (pointClosureDimension_le_affineChart h i v y t val).trans pointDim.le, by omega⟩

end DimensionGrowth.EtaleNearbyCycles
