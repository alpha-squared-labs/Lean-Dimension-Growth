/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePunctureLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricBoundary
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The actual discriminant open of the geometric projective parameter line
has a finite rational boundary. Its compact constant cohomology in degrees
at least two agrees with the ordinary cohomology of the projective line. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace DimensionGrowth.EtaleCompactSections

variable {U X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
  (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

include f in
/-- A finite boundary on a scheme locally of finite type over an algebraically
closed field is discrete and its points have the ground field as residue field. -/
theorem compactConstantCohomology_finiteBoundary [Finite {x : X // x ∉ Set.range j}]
    {R : Type} [_root_.Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    Function.Bijective (Sheaf.H.map (compactConstantInclusion j M) (n+2)) := by
  let Z : Set X := (Set.range j)ᶜ
  have hZ : IsClosed Z := j.isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding hZ.isClosedEmbedding_subtypeVal
  have : Finite Z := inferInstanceAs (Finite {x : X // x ∉ Set.range j})
  have pointClosed (x : Z) : IsClosed {(x : X)} := by
    simpa only [Set.image_singleton] using
      hZ.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := x))
  let p := fun x : Z ↦ pointOfClosedPoint f x.1 (pointClosed x)
  have inst (x : Z) : IsClosedImmersion (p x) :=
    isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp f x.1 (pointClosed x))
  apply compactConstantInclusion_cohomology_bijective p j M _ _ n
  · intro a b h
    exact Subtype.ext (by simpa [p] using h)
  · intro x hx
    exact ⟨⟨x,hx⟩, pointOfClosedPoint_apply ..⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "ι" => algebraMap k (Alg k)
local notation "C" => parameterCompactification κ (fixedSquareDiscriminant (ι m) (ι d) (ι e))

/-- The actual Kummer base open and every constant coefficient module, including
the regular additive group ring at precision one. Degree two is the case n=0. -/
theorem pencilConstantCompactCohomology_bijective {R : Type} [_root_.Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    Function.Bijective (Sheaf.H.map (compactConstantInclusion (C).j M) (n+2)) := by
  have : Finite {x : (C).Xbar // x ∉ Set.range (C).j} :=
    Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  exact compactConstantCohomology_finiteBoundary (C).j (C).p M n

end DimensionGrowth.FixedSquareEllipticOpen
