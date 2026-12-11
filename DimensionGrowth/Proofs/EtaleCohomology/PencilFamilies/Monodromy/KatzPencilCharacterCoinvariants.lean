/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilWild
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPolynomialTwistSwan
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierWildLattice

/-! The local character step of Katz Corollary 14. The absolute Swan
conductor of the linear Artin–Schreier character at infinity is one.
On the same geometric generic point the original pencil representation
is trivial on positive upper inertia. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth.Katz.ProjectivePencil
open AffineEtaleStalk EtaleSpecialization EllipticArtinSchreier
open ArtinSchreierInfinity KloostermanPolynomialCover DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {n r : ℕ} (P : ProjectivePencil k n r)
variable {F Ω : Type} [Field F] [Field Ω] [IsSepClosed Ω] [Algebra F Ω]
  (a : Polynomial k →+* F) (i : ℕ)
local notation "V" => rationalStalk 2 (directImageTower 2 P.projection i) (geometricPoint (Ω := Ω) a)

/-- The representation on the actual rational higher-direct-image stalk,
with the action induced by the automorphisms of its site point. -/
def pencilStalkRepresentation : Representation ℚ_[2] (Gal(Ω/F)) (V) where
  toFun g := (rationalStalkMap 2 (directImageTower 2 P.projection i) (pointMap a g)).hom
  map_one' := by
    rw [pointMap_one]
    simp only [rationalStalkMap,adicStalkMap,GrothendieckTopology.Point.Hom.sheafFiber_id,
      CategoryTheory.Functor.whiskerLeft_id',CategoryTheory.Functor.map_id]
    exact congrArg ModuleCat.Hom.hom ((ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ_[2] ℚ_[2])).map_id
      (adicStalk 2 (directImageTower 2 P.projection i) (geometricPoint (Ω := Ω) a)))
  map_mul' g h := by
    rw [pointMap_mul,← rationalStalkMap_comp]
    rfl

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] [Fintype k]
local notation "L" => RatFunc K
local notation "E" => GenericPoint K
local notation "param" => Polynomial.eval₂RingHom (algebraMap k (L)) RatFunc.X
local notation "ρ" => extendLattice Coeff (pencilStalkRepresentation (Ω := E) P (param) i)
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- On the original geometric generic representation, the nontrivial
linear Artin–Schreier twist has zero coinvariants. This also holds
for the contragredient representation with the same twist. -/
theorem hasTrivialWildAction.twistedCoinvariants [NeZero (2 : E)] (h : P.hasTrivialWildAction p)
    (ψ : AddChar k Coeff) (nt : ψ ≠ 1) (z : E)
    (root : z ^ Fintype.card k-z = algebraMap (L) (E) RatFunc.X) :
    let χ := ArtinSchreierTwist.character ψ root
    Subsingleton (coefficientTwist (ρ) χ).Coinvariants ∧ Subsingleton (coefficientTwist (ρ).dual χ).Coinvariants := by
  intro χ
  have : CharP (L) p := charP_of_injective_algebraMap (algebraMap k (L)).injective p
  obtain ⟨O,above⟩ := existsProlongation («E» := E) (infinity K).valuationSubring
  have swan : coefficientSwan O (characterLine χ) = 1 := by
    have coord (a : L) (ha : a = value (Polynomial.X : Polynomial K))
        (e : z ^ Fintype.card k-z = algebraMap (L) (E) a) :
        coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ e)) = 1 := by
      subst a
      simpa only [Polynomial.natDegree_X,Nat.cast_one] using polynomialCharacterSwan_eq_degree
        (p := p) ψ nt (Polynomial.X : Polynomial K) (by simp) (by simp) e O above
    exact coord _ rfl root
  obtain ⟨t,g,pos,mem,non⟩ := exists_wildCharacter_of_swan_ne_zero O χ (swan ▸ one_ne_zero)
  have fixed := h (L) (E) (param) (upperAt (L) O t) (upperAt_proP (infinity K) infinity_surjective O above pos) i ⟨g,mem⟩
  have one : (ρ) g = 1 := by
    change (rationalStalkMap 2 _ (pointMap (param) g)).hom.baseChange Coeff = 1
    rw [fixed]
    exact LinearMap.baseChange_one ..
  have inv : (ρ) g⁻¹ = 1 := by
    have product := map_mul (ρ) g g⁻¹
    rwa [mul_inv_cancel,map_one,one,one_mul,eq_comm] at product
  refine ⟨coefficientTwist_coinvariants (ρ) χ g one non,coefficientTwist_coinvariants (ρ).dual χ g ?_ non⟩
  rw [Representation.dual_apply,inv]
  rfl

end DimensionGrowth.Katz.ProjectivePencil
