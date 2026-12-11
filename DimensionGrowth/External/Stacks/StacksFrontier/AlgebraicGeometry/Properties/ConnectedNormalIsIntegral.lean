/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct

/-! Connected locally Noetherian normal schemes are integral by Tag 033N. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace AlgebraicGeometry

/-- **A connected locally Noetherian normal scheme is integral.** By Tag 033N it is a disjoint
union of normal integral schemes, and a connected disjoint union has a single summand: the
underlying space of a coproduct of schemes is the disjoint union of the underlying spaces, and a
connected subset of a disjoint union lies in one summand. -/
theorem isIntegral_of_isNormal_of_connectedSpace (X : Scheme.{u}) [IsLocallyNoetherian X]
    [IsNormal X] [ConnectedSpace X] : IsIntegral X := by
  obtain ⟨ι, Y, -, hI, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).1 inferInstance
  have : ConnectedSpace (∐ Y : Scheme.{u}) :=
    e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous
  have : ConnectedSpace (Σ i, Y i) :=
    (sigmaMk Y).symm.surjective.connectedSpace (sigmaMk Y).symm.continuous
  obtain ⟨i, t, -, ht⟩ := Sigma.isConnected_iff.1 (isConnected_univ (α := Σ i, Y i))
  have hsurj : Function.Surjective (Sigma.ι Y i) := by
    intro z
    obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk Y).surjective z
    have hmem : (⟨j, y⟩ : Σ i, Y i) ∈ Sigma.mk i '' t := ht ▸ Set.mem_univ _
    obtain ⟨y', -, hy'⟩ := hmem
    cases hy'
    exact ⟨y', (sigmaMk_mk Y i y').symm⟩
  have : Surjective (Sigma.ι Y i) := ⟨hsurj⟩
  have : IsIso (Sigma.ι Y i) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  have := hI i
  have : IsIntegral (∐ Y : Scheme.{u}) := IsIntegral.of_isIso (Sigma.ι Y i)
  exact IsIntegral.of_isIso e.inv

end AlgebraicGeometry
