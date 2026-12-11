/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientTwistedCubic
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AmbientNormalizationDefect
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AmbientSexticSingularities
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The Hilbert polynomial of the projected complete-intersection curve
in the classification for a spanning singular component. This computes the graded pieces of the actual ideal
of a quadric and a cubic, over an arbitrary field and allowing a
reducible curve. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem quadricSurface_hilbertFunction {Q : Poly k 4} (hom : Q.IsHomogeneous 2)
    (nonzero : Q≠0) (t : ℕ) (large : 2≤t) :
    hilbertFunction (Ideal.span {Q}) t=(t+1)^2 := by
  have h := hypersurface_hilbertFunction_sum (d:=2) hom nonzero t large
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.sub_zero,show t+2-1=t+1 by omega] at h
  have first := Nat.choose_succ_right_eq (t+2) 1
  have second := Nat.choose_succ_right_eq (t+1) 1
  simp only [Nat.choose_one_right,Nat.add_sub_cancel,show t+2-1=t+1 by omega] at first second
  nlinarith

private theorem regularModQuadric {n : ℕ} {Q G : Poly k n} (coprime : IsRelPrime Q G) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {Q}) G) := by
  intro x y eq
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply coprime.dvd_of_dvd_mul_left
  rw [mul_sub]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  simpa only [map_mul] using eq

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The cubic cuts the quadric by a non-zero-divisor. The source
piece of the multiplication map and the quotient piece together
account for the entire target piece, in any number of variables. -/
theorem projectedCubic_hilbertRecurrence {n : ℕ} {Q G : Poly k n}
    (quadric : Q.IsHomogeneous 2) (cubic : G.IsHomogeneous 3) (coprime : IsRelPrime Q G)
    (t : ℕ) : hilbertFunction (Ideal.span {Q,G}) (3+t)+hilbertFunction (Ideal.span {Q}) t =
      hilbertFunction (Ideal.span {Q}) (3+t) := by
  let I := Ideal.span {Q}
  let J := Ideal.span {Q,G}
  let ι := Ideal.Quotient.mkₐ k I
  let κ := Ideal.Quotient.mkₐ k J
  let H := homogeneousSubmodule (Fin n) k
  let B (d) := (H d).map ι.toLinearMap
  have incl : I≤J := by rw [show J=I ⊔ Ideal.span {G} from Ideal.span_insert ..]; exact le_sup_left
  let μ : B t →ₗ[k] B (3+t) := (((LinearMap.mulLeft k (ι G)).comp (B t).subtype).codRestrict _
    (by rintro ⟨_,a,ha,rfl⟩; exact ⟨G*a,cubic.mul ha,map_mul ι G a⟩))
  let ρ := ((Ideal.Quotient.factorₐ k incl).toLinearMap.comp (B (3+t)).subtype)
  have inj : Function.Injective μ := fun x y eq ↦ Subtype.ext (regularModQuadric coprime (congrArg Subtype.val eq))
  have ker : ρ.ker=μ.range := by
    ext z
    obtain ⟨p,hp,hz⟩ := z.property
    constructor
    · intro van
      have mem : p∈J := Ideal.Quotient.eq_zero_iff_mem.mp (show κ p=0 from by
        change (Ideal.Quotient.factorₐ k incl) z.val=0 at van
        rw [←hz] at van
        exact van)
      obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp mem
      have part := congrArg (homogeneousComponent (3+t)) eq
      rw [map_add,component_mul_form quadric,component_mul_form cubic,homogeneousComponent_eq_self hp,
        ite_eq_left (by omega : 2≤3+t),ite_eq_left (by omega : 3≤3+t),Nat.add_sub_cancel_left] at part
      let d := homogeneousComponent t b
      refine ⟨⟨ι d,⟨d,homogeneousComponent_mem t b,rfl⟩⟩,Subtype.ext ?_⟩
      change ι G*ι d=z.val
      rw [←hz]
      change ι G*ι d=ι p
      simp only [←part,map_add,map_mul,show ι Q=0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),mul_zero,zero_add,d]
      exact mul_comm ..
    · rintro ⟨x,rfl⟩
      change (Ideal.Quotient.factorₐ k incl) (ι G*x.val)=0
      rw [map_mul,show (Ideal.Quotient.factorₐ k incl) (ι G)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))),zero_mul]
  have image : ρ.range=(H (3+t)).map κ.toLinearMap := by
    ext z
    constructor
    · rintro ⟨⟨_,p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨ι p,p,hp,rfl⟩,rfl⟩
  have dims := ρ.finrank_range_add_finrank_ker
  rw [image,ker,LinearMap.finrank_range_of_inj inj] at dims
  exact dims

/-- In projective three-space the Hilbert polynomial of a (2,3)
complete intersection is `6t−3`. Its arithmetic genus, `1−P(0)`,
is four. Both assertions use the projective coordinate ideal. -/
theorem projectedCubic_hilbertPolynomial {Q G : Poly k 4}
    (quadric : Q.IsHomogeneous 2) (cubic : G.IsHomogeneous 3) (nonzero : Q≠0)
    (coprime : IsRelPrime Q G) :
    let P : Polynomial ℚ := 6*Polynomial.X-3
    (∀ t : ℕ, 5≤t → P.eval (t:ℚ)=hilbertFunction (Ideal.span {Q,G}) t) ∧ 1-P.eval 0=4 := by
  constructor
  · intro t large
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤t by omega)
    have step := projectedCubic_hilbertRecurrence quadric cubic coprime m
    rw [quadricSurface_hilbertFunction quadric nonzero m (by omega),
      quadricSurface_hilbertFunction quadric nonzero (3+m) (by omega)] at step
    have value : hilbertFunction (Ideal.span {Q,G}) (3+m)+3=6*(3+m) := by nlinarith
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast value.symm)
  · norm_num

/-- The scheme cut out by the coprime quadric and cubic has projective
dimension one and degree six, including reducible sections. -/
theorem projectedCubic_dimDegree {Q G : Poly k 4} (quadric : Q.IsHomogeneous 2)
    (cubic : G.IsHomogeneous 3) (nonzero : Q≠0) (coprime : IsRelPrime Q G) :
    DimDegree (Ideal.span {Q,G}) 1 6 := by
  let P : Polynomial ℚ := Polynomial.C 6*Polynomial.X-Polynomial.C 3
  have deg : P.natDegree=1 := Polynomial.natDegree_sub_C.trans (Polynomial.natDegree_C_mul_X 6 (by norm_num))
  have lc : P.leadingCoeff=6 := by rw [Polynomial.leadingCoeff,deg]; simp [P]
  refine ⟨P,fun z ↦ by rw [z,Polynomial.natDegree_zero] at deg; contradiction,deg,by simp [lc],5,?_⟩
  intro t large
  simpa [P] using (projectedCubic_hilbertPolynomial quadric cubic nonzero coprime).1 t large

/-- Five distinct points of Jacobian rank at most one cannot all be
exclusive to a single nondegenerate integral component of the
projected (2,3) curve. The complementary scheme can be reducible. -/
theorem projectedCubic_fivePoints_residualComponent [IsAlgClosed k] {Q G : Poly k 4}
    (quadric : Q.IsHomogeneous 2) (cubic : G.IsHomogeneous 3) (nonzero : Q≠0)
    (coprime : IsRelPrime Q G) (I J : Ideal (Poly k 4))
    (union : I ⊓ J=Ideal.span {Q,G}) (prime : IsProjectiveIdeal I)
    {δ : ℕ} (degree : DimDegree I 1 δ) (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0)
    (T : Finset (Point k 4)) (size : T.card=5) (on : ∀ p∈T,p∈idealPoints I)
    (jacobian : ∀ p∈T,∃ a b : k,(a≠0 ∨ b≠0) ∧
      ∀ v,a*eval p.rep (polar Q v)+b*eval p.rep (polar G v)=0) :
    ∃ p∈T,p∈idealPoints J := by
  by_contra! away
  have sub : Ideal.span {Q,G}≤I := union ▸ inf_le_left
  have small := degree_le_of_ideal_le sub (projectedCubic_dimDegree quadric cubic nonzero coprime) degree
  have singular (p) (hp : p∈T) : 3≤finrank k (curveConeTangent I p.rep) := by
    obtain ⟨a,b,nonzero,rel⟩ := jacobian p hp
    have qzero : eval p.rep Q=0 := on p hp Q (sub (Ideal.subset_span (Set.mem_insert _ _)))
    have gzero : eval p.rep G=0 := on p hp G (sub (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [←curveConeTangent_inter_of_avoids I J p.rep (on p hp) (away p hp),union]
    exact spaceSection_tangentRank_of_dependentPolars Q G p.rep qzero gzero a b nonzero rel
  have lower := spaceCurve_fiveSingular_degree I prime degree spans T size on singular
  omega

/-- The ambient Jacobian rank defect survives restriction along
every linear map, including a three-space through the marked point. -/
theorem section_dependentPolars_of_ambientJacobian {n m : ℕ} (Q G : Poly k n)
    (L : Vec k m →ₗ[k] Vec k n) (x : Vec k m) (low : (jacobian ![Q,G] (L x)).rank<2) :
    ∃ a b : k,(a≠0 ∨ b≠0) ∧ ∀ v,
      a*eval x (polar (linearPullback L Q) v)+b*eval x (polar (linearPullback L G) v)=0 := by
  have coefficients : ∃ a b : k,(a≠0 ∨ b≠0) ∧
      ∀ i,a*gradientAt Q (L x) i+b*gradientAt G (L x) i=0 := by
    by_cases zero : gradientAt Q (L x)=0
    · exact ⟨1,0,.inl one_ne_zero,fun i ↦ by simp [zero]⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp zero
    refine ⟨-gradientAt G (L x) j,gradientAt Q (L x) j,.inr hj,fun i ↦ ?_⟩
    linear_combination (pairRank_minors Q G _).mp low j i
  obtain ⟨a,b,nonzero,rel⟩ := coefficients
  refine ⟨a,b,nonzero,fun v ↦ ?_⟩
  simp only [polar_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient,dot,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by linear_combination (L v i)*rel i

/-- In a proper linear three-space section with the indicated
scheme-theoretic decomposition, five ambient rank-defect points on
one integral spanning component force a point of the residual curve. -/
theorem projectedCubic_linearSection_fivePoints [IsAlgClosed k] {n : ℕ}
    {Q G : Poly k n} (quadric : Q.IsHomogeneous 2) (cubic : G.IsHomogeneous 3)
    (L : Vec k 4 →ₗ[k] Vec k n) (nonzero : linearPullback L Q≠0)
    (coprime : IsRelPrime (linearPullback L Q) (linearPullback L G)) (I J : Ideal (Poly k 4))
    (union : I ⊓ J=Ideal.span {linearPullback L Q,linearPullback L G}) (prime : IsProjectiveIdeal I)
    {δ : ℕ} (degree : DimDegree I 1 δ) (spans : ∀ F∈I,F.IsHomogeneous 1 → F=0)
    (T : Finset (Point k 4)) (size : T.card=5) (on : ∀ p∈T,p∈idealPoints I)
    (singular : ∀ p∈T,L p.rep∈singularCI ![Q,G]) : ∃ p∈T,p∈idealPoints J :=
  projectedCubic_fivePoints_residualComponent (homogeneous_linearPullback L quadric)
    (homogeneous_linearPullback L cubic) nonzero coprime I J union prime degree spans T size on
    (fun p h ↦ section_dependentPolars_of_ambientJacobian Q G L p.rep (singular p h).2)

/-- The graded union sequence, written directly on the coordinate
ideals. This also counts nontransverse intersections with length. -/
theorem projectedCurves_unionHilbert {n : ℕ} (I J : Ideal (Poly k n))
    (gradedI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (gradedJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k)) (t : ℕ) :
    hilbertFunction (I ⊓ J) t + hilbertFunction (I ⊔ J) t =
      hilbertFunction I t + hilbertFunction J t := by
  let H := homogeneousSubmodule (Fin n) k t
  let _ : Module.Finite k H := TauCeti.homogeneousSubmodule_moduleFinite t
  let π (A : Ideal (Poly k n)) := (Ideal.Quotient.mkₐ k A).toLinearMap.comp H.subtype
  let W (A : Ideal (Poly k n)) := LinearMap.ker (π A)
  have mem (A) (p : H) : p∈W A ↔ p.val∈A := Ideal.Quotient.eq_zero_iff_mem
  have dim (A) : hilbertFunction A t+finrank k (W A)=finrank k H := by
    have range : (π A).range=H.map (Ideal.Quotient.mkₐ k A).toLinearMap :=
      (LinearMap.range_comp _ _).trans (congrArg (Submodule.map _) H.range_subtype)
    have dims := (π A).finrank_range_add_finrank_ker
    rw [range] at dims
    exact dims
  have inter : W (I ⊓ J)=W I ⊓ W J := by
    ext p
    exact (mem _ p).trans ((mem I p).and (mem J p)).symm
  have union : W (I ⊔ J)=W I ⊔ W J := by
    apply le_antisymm _ (sup_le (fun p hp ↦ (mem _ p).mpr (Ideal.mem_sup_left ((mem _ p).mp hp)))
      (fun p hp ↦ (mem _ p).mpr (Ideal.mem_sup_right ((mem _ p).mp hp))))
    intro p hp
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp ((mem _ p).mp hp)
    have sum := congrArg (homogeneousComponent t) eq
    rw [map_add,homogeneousComponent_eq_self p.property] at sum
    exact Submodule.mem_sup.mpr ⟨⟨_,homogeneousComponent_mem t a⟩,
      (mem _ _).mpr (homogeneousComponent_mem_of_mem gradedI ha t),⟨_,homogeneousComponent_mem t b⟩,
      (mem _ _).mpr (homogeneousComponent_mem_of_mem gradedJ hb t),Subtype.ext sum⟩
  have dims := Submodule.finrank_sup_add_finrank_inf_eq (W I) (W J)
  have di := dim (I ⊓ J)
  have du := dim (I ⊔ J)
  rw [inter] at di
  rw [union] at du
  have := dim I
  have := dim J
  omega

/-- If the section is the scheme-theoretic union of two twisted
cubics, their Hilbert polynomials `3t+1` force the intersection
scheme's Hilbert polynomial to be the constant five. -/
theorem projectedCubic_intersectionFive {Q G : Poly k 4} (quadric : Q.IsHomogeneous 2)
    (cubic : G.IsHomogeneous 3) (nonzero : Q≠0) (coprime : IsRelPrime Q G)
    (b c : Basis (Fin 4) k (homogeneousSubmodule (Fin 2) k 3))
    (union : twistedCubicIdeal b ⊓ twistedCubicIdeal c=Ideal.span {Q,G}) {t : ℕ} (large : 5≤t) :
    hilbertFunction (twistedCubicIdeal b ⊔ twistedCubicIdeal c) t=5 := by
  have hp := (projectedCubic_hilbertPolynomial quadric cubic nonzero coprime).1 t large
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat] at hp
  have h := projectedCurves_unionHilbert _ _ (twistedCubicIdeal_graded b) (twistedCubicIdeal_graded c) t
  rw [union,twistedCubicIdeal_hilbertFunction,twistedCubicIdeal_hilbertFunction] at h
  have eq : 6*t=hilbertFunction (Ideal.span {Q,G}) t+3 := by exact_mod_cast (sub_eq_iff_eq_add.mp hp)
  omega

end DimensionGrowth
