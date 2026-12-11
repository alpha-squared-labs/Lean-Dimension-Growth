/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusDescent

/-! The scheme and projections used in the geometric Frobenius base change,
extracted from ArithmeticFrobeniusInverse. -/

@[expose] public noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Stacks.Frobenius

/-- The structure morphism `Spec K ⟶ Spec k` of an extension field `K` of `k`. -/
public abbrev specAlgebraMap (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] :
    Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

section BaseChange

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (K : Type u) [Field K] [Algebra k K]

/-- The base change `X_K = X ×_{Spec k} Spec K` of a scheme `X` over `k` to an extension
field `K`. -/
@[ega "IV 6.7.7"]
public abbrev fieldBaseChange : Scheme.{u} :=
  pullback X.hom (specAlgebraMap k K)

/-- The projection `X_K ⟶ X` of the base change of `X` to the extension field `K`. -/
@[ega "IV 6.7.7"]
public abbrev fieldBaseChangeProj : fieldBaseChange X K ⟶ X.left :=
  pullback.fst X.hom (specAlgebraMap k K)

variable [Fintype k] (p f : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ f)

/-- The base change `π_X × id` to `K` of the geometric Frobenius `π_X` of `X`. -/
public def geometricFrobeniusBaseChange :
    fieldBaseChange X K ⟶ fieldBaseChange X K :=
  pullback.lift (pullback.fst _ _ ≫ (geometricFrobenius X p f hcard).left)
    (pullback.snd _ _)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

/-- `π_X × id` lies over `π_X`. -/
@[reassoc (attr := simp)]
public lemma geometricFrobeniusBaseChange_comp_fst :
    geometricFrobeniusBaseChange X K p f hcard ≫ pullback.fst X.hom (specAlgebraMap k K) =
      pullback.fst X.hom (specAlgebraMap k K) ≫ (geometricFrobenius X p f hcard).left :=
  pullback.lift_fst _ _ _

/-- `π_X × id` is the identity on the second factor. -/
@[reassoc (attr := simp)]
public lemma geometricFrobeniusBaseChange_comp_snd :
    geometricFrobeniusBaseChange X K p f hcard ≫ pullback.snd X.hom (specAlgebraMap k K) =
      pullback.snd X.hom (specAlgebraMap k K) :=
  pullback.lift_snd _ _ _

end BaseChange
end Stacks.Frobenius
