/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPolynomialCover
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSchemeMonodromy
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SheafFrobeniusMatrices
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.MatrixCoinvariantFrobenius

/-! Geometric monodromy of the Artin–Schreier character of a polynomial
on the line. The coefficient field is arbitrary, including coefficients
of odd residue characteristic for curves in characteristic two. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ArtinSchreierTwist ArtinSchreierTwist.SchemeMonodromy KloostermanPolynomialCover

variable {k K F Ω A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
  [CommRing A] [ConnectedSpace (Spec (.of A))]

omit [IsAlgClosed Ω] in
private theorem fixes_finite_image (K : Type) [Field K] [IsAlgClosed K] [Algebra K F]
    {L : Type} [Field L] [Finite L] (i : L →+* Ω) (g : Ω ≃ₐ[F] Ω) (a : L) :
    g (i a) = i a := by
  let := Fintype.ofFinite L
  let j := (algebraMap F Ω).comp (algebraMap K F)
  let P := (X^(Fintype.card L) - X : K[X])
  have root : (P.map j).IsRoot (i a) := by
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
  obtain ⟨b,hb⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot
    (X_pow_sub_X_ne_zero Fintype.one_lt_card) root
  rw [← hb]
  exact g.commutes _

/-- At a geometric point with an algebraically closed constant subfield,
automorphisms over the geometric function field fix the arithmetic base. -/
theorem localGalois_geometric (K : Type) [Field K] [IsAlgClosed K] [Algebra K F]
    (φ : A →+* F) (g : Ω ≃ₐ[F] Ω) (f : Spec (.of A) ⟶ Spec (.of k)) :
    etaleFundamentalGroupMap f (basePoint ((algebraMap F Ω).comp φ)) (localGalois φ g) = 1 := by
  let x := basePoint ((algebraMap F Ω).comp φ)
  apply Aut.ext
  ext V q
  apply Subtype.ext
  change ((etaleFundamentalGroupMonoidHom f x (localGalois φ g)).asIso.app V |>.hom q).val = q.val
  rw [etaleFundamentalGroupMonoidHom_app_apply]
  change (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ pullback.lift q.val x.hom q.property) ≫
    pullback.fst V.hom f = q.val
  rw [Category.assoc, pullback.lift_fst]
  obtain ⟨⟨v,i⟩,e⟩ := (Scheme.SpecToEquivOfField Ω V.left).symm.surjective q.val
  have : IsFinite V.hom := V.prop.1
  have : DiscreteTopology V.left := discreteTopology_of_isFinite_over_field k V.hom
  let : Finite (V.left.residueField v) := Stacks.EtaleCohomology.finite_residueField (X := V.left) V.hom v (isClosed_singleton)
  rw [← e, Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun h ↦ Spec.map h ≫ V.left.fromSpecResidueField v)
    (CommRingCat.hom_ext (RingHom.ext (fixes_finite_image K i.hom g)))

variable {C : Type} [Field C] [Algebra k A] [IsDomain A] [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] [Normal F Ω]

/-- A prime-field quotient for each nonzero scalar detects a nonidentity
action of the scheme character inside the geometric fundamental group. -/
theorem phaseCharacter_geometric_ne_one (K : Type) [Field K] [IsAlgClosed K] [Algebra K F]
    (φ : A →+* F) (scalars : ∀ a : k, φ (algebraMap k A a) = algebraMap k F a) (r : A)
    (irr : ∀ a : k, a ≠ 0 → Irreducible (X^(ringChar k)-X-Polynomial.C (algebraMap k F a * φ r) : F[X]))
    (ψ : AddChar k C) (nt : ψ ≠ 1) (f : Spec (.of A) ⟶ Spec (.of k)) :
    let x := basePoint ((algebraMap F Ω).comp φ)
    ∃ γ ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker,
      SchemeMonodromy.character r ψ x (fibreLift (k := k) r x) γ ≠ 1 := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  let x := basePoint ((algebraMap F Ω).comp φ)
  let v := fibreLift (k := k) r x
  let et := (finiteEtale_fibre k A r).1
  let b := (algebraMap F Ω).comp φ
  let z := ((siteLiftsEquiv (k := k) b r et).trans (rootAtPoint r et b)) v
  have nontrivial := topTwistCharacter_generic_ne_one (p := p) (φ r) irr ψ nt z.property
  by_contra trivial
  apply nontrivial
  apply MonoidHom.ext
  intro g
  rw [← character_localGalois r ψ φ scalars et v g]
  by_contra moved
  exact trivial ⟨_, localGalois_geometric K φ g f, moved⟩

open Stacks.EtaleCohomology

private theorem scalarCoinvariants {Γ : Type*} [Group Γ] (χ : Γ →* Cˣ)
    (H : Subgroup Γ) (moved : ∃ g ∈ H, χ g ≠ 1) :
    Subsingleton (Representation.Coinvariants
      ((matrixRepresentation ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ)).comp H.subtype)) := by
  obtain ⟨g,hg,ng⟩ := moved
  let ρ := (matrixRepresentation ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ)).comp H.subtype
  let a : C := χ g
  have nonzero : a - 1 ≠ 0 := sub_ne_zero.mpr fun ha ↦ ng (Units.ext ha)
  have kill (v : Fin 1 → C) : Representation.Coinvariants.mk ρ v = 0 := by
    have action : ρ ⟨g,hg⟩ v = a • v := by
      funext i
      exact Matrix.mulVec_diagonal (fun _ : Fin 1 ↦ a) v i
    have eq := Representation.Coinvariants.mk_self_apply ρ (⟨g,hg⟩ : H) v
    rw [action, map_smul] at eq
    exact (smul_eq_zero.mp (show (a - 1) • Representation.Coinvariants.mk ρ v = 0 by
      rw [sub_smul, one_smul, eq, sub_self])).resolve_left nonzero
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := Representation.Coinvariants.mk_surjective ρ x
  obtain ⟨w,rfl⟩ := Representation.Coinvariants.mk_surjective ρ y
  exact (kill v).trans (kill w).symm

variable (k K) [Algebra k K]

/-- The geometric generic point of the arithmetic polynomial line, over an
algebraic closure of its function field after extending the constants. -/
abbrev polynomialGenericPoint (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (RatFunc K) Ω] :
    GeometricPoint (Spec (.of k[X])) :=
  basePoint ((algebraMap (RatFunc K) Ω).comp
    ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap k K))))

variable {k} (Ω) [Algebra (RatFunc K) Ω] [Normal (RatFunc K) Ω] [IsScalarTower k (RatFunc K) Ω]

/-- A nontrivial character still moves the geometric generic fibre after
passing to the algebraic closure of the constant field. -/
theorem polynomialPhase_geometricMoved (P : k[X]) (pos : 0 < P.natDegree)
    (tame : ¬ringChar k ∣ P.natDegree) (ψ : AddChar k C) (nt : ψ ≠ 1) :
    let x := polynomialGenericPoint k K Ω
    ∃ γ ∈ (etaleFundamentalGroupMap (Spec.algebraMap k k[X]) x).toMonoidHom.ker,
      character P ψ x (fibreLift (k := k) P x) γ ≠ 1 := by
  let i := (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap k K))
  apply phaseCharacter_geometric_ne_one K i _ P _ ψ nt
  · intro a
    change algebraMap K[X] (RatFunc K) ((Polynomial.C a).map (algebraMap k K)) = _
    rw [Polynomial.map_C, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    exact IsScalarTower.algebraMap_apply K K[X] (RatFunc K) _ |>.symm
  · have deg : (P.map (algebraMap k K)).natDegree = P.natDegree := natDegree_map _
    exact polynomialPhase_scalarQuotient_irreducible (P.map (algebraMap k K)) (deg ▸ pos) (deg ▸ tame)

/-- Actual geometric coinvariants of the scheme representation for any
nontrivial coefficient-field character, including in residue characteristic two. -/
theorem polynomialPhase_geometricCoinvariants (P : k[X]) (pos : 0 < P.natDegree)
    (tame : ¬ringChar k ∣ P.natDegree) (ψ : AddChar k C) (nt : ψ ≠ 1) :
    let x := polynomialGenericPoint k K Ω
    Subsingleton (Representation.Coinvariants ((matrixRepresentation (phaseRepresentation P ψ x)).comp
      (etaleFundamentalGroupMap (Spec.algebraMap k k[X]) x).toMonoidHom.ker.subtype)) := by
  exact scalarCoinvariants _ _ (polynomialPhase_geometricMoved K Ω P pos tame ψ nt)

end DimensionGrowth
