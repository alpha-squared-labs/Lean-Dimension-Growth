/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticOpen
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticComplexCharacterTwist

/-! The additive torsor on the same discriminant open as the elliptic
pencil. Its coordinates, points over a specified base point and their
geometric Frobenius values are taken from one finite étale algebra. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist

variable (k : Type*) [Field k] [Fintype k] {A : Type*} [CommRing A] (r : A)

def equation : A[X] := X ^ Fintype.card k - (X + Polynomial.C r)

abbrev Cover := AdjoinRoot (equation k r)
abbrev generator : Cover k r := AdjoinRoot.root (equation k r)

omit [Field k] in
theorem generator_equation :
    generator k r ^ Fintype.card k - generator k r = AdjoinRoot.of (equation k r) r := by
  have zero : AdjoinRoot.mk (equation k r) (equation k r) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (equation k r) (X ^ Fintype.card k - (X + Polynomial.C r)) = 0 at zero
  rw [map_sub, map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at zero
  change generator k r ^ Fintype.card k - (generator k r + AdjoinRoot.of (equation k r) r) = 0 at zero
  linear_combination zero

/-- Points of the cover over any specified affine point, with its base
map kept in the type. -/
abbrev PointsOver {S : Type*} [CommRing S] (f : A →+* S) :=
  {g : Cover k r →+* S // g.comp (AdjoinRoot.of (equation k r)) = f}

/-- This describes arbitrary ring-valued points, including geometric
points of the generic and closed fibres. -/
def pointsEquiv {S : Type*} [CommRing S] (f : A →+* S) :
    PointsOver k r f ≃ {x : S // x ^ Fintype.card k - x = f r} where
  toFun g := ⟨g.val (generator k r), by
    rw [← map_pow, ← map_sub, generator_equation]
    exact DFunLike.congr_fun g.property r⟩
  invFun x :=
    let eq : (equation k r).eval₂ f x.val = 0 := by
      simp only [equation, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
      linear_combination x.property
    ⟨AdjoinRoot.lift f x.val eq, AdjoinRoot.lift_comp_of eq⟩
  left_inv g := by
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext
    · rw [AdjoinRoot.lift_comp_of, g.property]
    · rw [AdjoinRoot.lift_root]
  right_inv x := by
    apply Subtype.ext
    apply AdjoinRoot.lift_root (f := equation k r)
    simp only [equation, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    linear_combination x.property

@[simp] theorem pointsEquiv_generator {S : Type*} [CommRing S] (f : A →+* S) (g : PointsOver k r f) :
    (pointsEquiv k r f g : S) = g.val (generator k r) := rfl

/-- Every geometric fibre is a torsor under the given finite constant
field, including when it is not the prime field. -/
theorem point_translations {Ω : Type*} [Field Ω] [Algebra k Ω] [IsSepClosed Ω]
    (f : A →+* Ω) :
    Nonempty (PointsOver k r f) ∧
      ∀ g h : PointsOver k r f, ∃! a : k,
        h.val (generator k r) = g.val (generator k r) + algebraMap k Ω a := by
  obtain ⟨z, hz⟩ := exists_root k Ω (f r)
  refine ⟨⟨(pointsEquiv k r f).symm ⟨z, hz⟩⟩, fun g h ↦ ?_⟩
  simpa only [pointsEquiv_generator] using
    (fibre_translations (f r) ((pointsEquiv k r f) g).property _).mp ((pointsEquiv k r f) h).property

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.FixedSquareEllipticOpen

open ArtinSchreierTwist EllipticArtinSchreier

variable {k : Type} [Field k] [Fintype k] (m d e : k)

def parameter : Ring m d e := algebraMap k[X] (Ring m d e) X
abbrev characterCover := Cover k (parameter m d e)

/-- The rank-q finite étale cover is defined on the entire elliptic open,
simultaneously for every smooth fibre. -/
theorem characterCover_etale [NeZero (2:k)] [NeZero (3:k)] :
    Algebra.Etale (Ring m d e) (characterCover m d e) ∧
      Nonempty (Module.Basis (Fin (Fintype.card k)) (Ring m d e) (characterCover m d e)) := by
  have nz : fixedSquareDiscriminant m d e ≠ 0 := by
    intro zero
    have degree := fixedSquareDiscriminant_degree m d e
    simp [zero] at degree
  let _ : IsDomain (Ring m d e) := Localization.Away.isDomain nz
  exact finiteEtale_fibre k (Ring m d e) (parameter m d e)

variable {E Ω : Type} [Field E] [Fintype E] [Algebra k E] [Field Ω] [Algebra E Ω]
  [Algebra k Ω] [IsScalarTower k E Ω]

omit [Fintype k] [Fintype E] in
theorem characterCover_parameter (t : E) (f : Ring m d e →+* E)
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k E) t) :
    f (parameter m d e) = t := by
  simpa only [parameter, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X] using DFunLike.congr_fun over X

/-- The image of the distinguished generator under an actual geometric
point of the cover gives the original complex trace in that fibre.
The same scalar is pure of weight zero in the 2-adic realization. -/
theorem characterCover_frobenius [Algebra.IsAlgebraic E Ω]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (t : E) (f : Ring m d e →+* E)
    (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k E) t)
    (g : PointsOver k (parameter m d e) ((algebraMap E Ω).comp f)) :
    ∃ root : (g.val (generator k (parameter m d e))) ^ Fintype.card k -
        g.val (generator k (parameter m d e)) = algebraMap E Ω t,
      let α : Coeff := character (twoAdicLift ι ψ) root (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω)⁻¹
      ι α = ψ (Algebra.trace k E t) ∧ TauCeti.IsIotaPure ι (Fintype.card E) 0 α := by
  have hr := (pointsEquiv k (parameter m d e) ((algebraMap E Ω).comp f) g).property
  change _ = algebraMap E Ω (f (parameter m d e)) at hr
  rw [pointsEquiv_generator, characterCover_parameter m d e t f over] at hr
  exact ⟨hr, twoAdicLift_frobenius ι ψ hr⟩

end DimensionGrowth.FixedSquareEllipticOpen
