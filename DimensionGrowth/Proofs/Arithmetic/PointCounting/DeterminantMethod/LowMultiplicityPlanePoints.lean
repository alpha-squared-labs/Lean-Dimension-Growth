/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityPlanePoints
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LowMultiplicityPrimeBudget
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectivePlaneMultiplicityDeterminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic

/-! In each low-multiplicity residue class a single degree-(δ−1)
equation contains all original number-field points of bounded relative
height in that class. The class may be singular. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Matrix Module
open scoped Classical BigOperators
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {A : ℝ} {F : Poly K 3}

theorem lowMultiplicity_classEquation {k : Type} [Field k] (model : PlaneCurveIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (aOne : 1≤A) {B : ℝ} (bTwo : 2≤B) (degree : 16≤δ)
    (red : 𝓞 K →+* k) (surj : Function.Surjective red) (hp : RingHom.ker red≠⊥)
    (large : 8*(3*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log (RingHom.ker red).absNorm)
    (b : Vec k 3) (nb : b≠0) {μ : ℕ} (pos : 0<μ) (small : (μ:ℝ)*(1+Real.log B)≤δ)
    (order : pointOrderAtLeast (MvPolynomial.map red model.equation) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map red model.equation) b (μ+1))
    (T : Finset (Point K 3)) (height : ∀ p∈T, p∈atHeight (hypersurface F) B)
    (repr : ∀ p∈T, ∃ a : k, a≠0 ∧ red ∘ model.x p=a • b) :
    ∃ G : Poly K 3, G≠0 ∧ G.IsHomogeneous (δ-1) ∧ ∀ p∈T, p∈hypersurface G := by
  let t := δ-1
  let s := (t+2).choose 2
  let P := RingHom.ker red
  have size : (δ+1).choose 2=s := by dsimp only [s,t]; congr 1; omega
  have U : 0≤A*B := mul_nonneg (zero_le_one.trans aOne) (by linarith)
  have width (p : T) (j : Fin 3) : integralWidth (model.x p.val j : K) (A*B) := by
    have w := model.width p.val j
    exact ⟨w.1,fun v ↦ (w.2 v).trans (mul_le_mul_of_nonneg_left (height _ p.property).2 (zero_le_one.trans aOne))⟩
  obtain ⟨G,nG,hG,van⟩ := ternaryInterpolation_of_vanishingMinors t (fun p : T ↦ model.x p.val) (A*B) width (by
    intro _ rows p deg entries
    let y (i : Fin s) := model.x (rows i).val
    let D : Matrix (Fin s) (Fin s) (𝓞 K) := of fun i j ↦ eval (y i) (p j)
    obtain ⟨v,dv,num⟩ := projectivePlane_multiplicityDet red surj hp model.equation model.homogeneous y
      (fun i ↦ model.point_on hom _ (height _ (rows i).property).1) b nb
      (fun i ↦ repr _ (rows i).property) pos order exactOrder p deg
    change D.det∈P^v at dv
    by_contra nd
    change D.det≠0 at nd
    have pn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)
    have budget := lowMultiplicity_normBudget K aOne bTwo (Nat.cast_pos.mpr pn) large degree pos small
      (by change ((δ+1).choose 2:ℝ)^2/(2*μ)-2*((δ+1).choose 2)≤v; rw [size]; exact num)
    change (((δ+1).choose 2).factorial:ℝ)^finrank ℚ K*(A*B)^((δ-1)*(δ+1).choose 2)<(P.absNorm:ℝ)^v at budget
    rw [size] at budget
    have lo := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nd)))
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr dv)))
    rw [map_pow] at lo
    let φ := algebraMap (𝓞 K) K
    have up := integralDet_width (D.map φ) ((A*B)^t) (pow_nonneg U _) entries
    rw [show (D.map φ).det=φ D.det from (φ.map_det D).symm,Fintype.card_fin,←pow_mul] at up
    have cap := norm_le_relativeWidth (mul_nonneg (by positivity) (pow_nonneg U _)) D.det up
    exact budget.not_ge (((by exact_mod_cast lo) : (P.absNorm:ℝ)^v ≤ (Ideal.span {D.det}).absNorm).trans cap))
  refine ⟨G,nG,hG,?_⟩
  intro p hp
  obtain ⟨a,na,lift⟩ := model.lifts p
  have zero := van ⟨p,hp⟩
  change eval ((algebraMap (𝓞 K) K) ∘ model.x p) G=0 at zero
  rw [lift,hG.eval_smul] at zero
  exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ na)

def PlaneCurveIntegralFrame.lowPoints (model : PlaneCurveIntegralFrame F δ A) (B : ℝ)
    (P : Ideal (𝓞 K)) (maximal : P.IsMaximal) (m : ℕ) : Set (Point K 3) :=
  {p | p∈atHeight (hypersurface F) B ∧ ¬residueOrderAtLeast P maximal model.equation (model.x p) m}

/-- All low-multiplicity residue classes at one prime ideal, with at
most q²+q+1 equations regardless of the degree of the special fibre. -/
theorem lowMultiplicity_primeEquations (model : PlaneCurveIntegralFrame F δ A) (hom : F.IsHomogeneous δ)
    (aOne : 1≤A) {B : ℝ} (bTwo : 2≤B) (degree : 16≤δ)
    (P : Ideal (𝓞 K)) (maximal : P.IsMaximal) (np : P≠⊥) (content : A<P.absNorm)
    (large : 8*(3*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log P.absNorm)
    (m : ℕ) (cutoff : ∀ μ<m, (μ:ℝ)*(1+Real.log B)≤δ) :
    ∃ cuts : Finset (Poly K 3), cuts.card≤P.absNorm^2+P.absNorm+1 ∧
      (∀ G∈cuts, G≠0 ∧ G.IsHomogeneous (δ-1)) ∧
      ∀ p∈model.lowPoints B P maximal m, ∃ G∈cuts, p∈hypersurface G := by
  let _ := maximal
  let k := 𝓞 K ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  let _ : Finite k := Ring.HasFiniteQuotients.finiteQuotient np
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype (Point k 3) := Fintype.ofFinite _
  let red := Ideal.Quotient.mk P
  have ker : RingHom.ker red=P := Ideal.mk_ker
  let f := MvPolynomial.map red model.equation
  have fh : f.IsHomogeneous δ := model.homogeneous.map red
  let proj (p : Point K 3) : Point k 3 := Projectivization.mk k (red ∘ model.x p) (model.pointReduction P content p)
  have scale (p : Point K 3) (b : Point k 3) (eq : proj p=b) : ∃ a : k, a≠0 ∧ red ∘ model.x p=a • b.rep := by
    obtain ⟨a,h⟩ := (Projectivization.mk_eq_mk_iff k _ _ (model.pointReduction P content p) b.rep_ne_zero).mp
      (eq.trans b.mk_rep.symm)
    exact ⟨a,a.ne_zero,h.symm⟩
  let X := model.lowPoints B P maximal m
  have finite : X.Finite := (atHeight_finite (hypersurface F) B).subset (fun p hp ↦ hp.1)
  let fibre (b : Point k 3) := finite.toFinset.filter (fun p ↦ proj p=b)
  have cut (b : Point k 3) : ∃ G : Poly K 3, G≠0 ∧ G.IsHomogeneous (δ-1) ∧ ∀ p∈fibre b, p∈hypersurface G := by
    by_cases nonempty : (fibre b).Nonempty
    · obtain ⟨z,hz⟩ := nonempty
      have low := (finite.mem_toFinset.mp (Finset.mem_filter.mp hz).1).2
      obtain ⟨a,na,eq⟩ := scale z b (Finset.mem_filter.mp hz).2
      have on := model.point_on hom z (finite.mem_toFinset.mp (Finset.mem_filter.mp hz).1).1.1
      have reduced : eval (red ∘ model.x z) f=0 := (MvPolynomial.map_eval red _ _).symm.trans ((congrArg red on).trans (map_zero red))
      rw [eq,fh.eval_smul] at reduced
      obtain ⟨μ,pos,below,order,exactOrder⟩ := exists_exactPointOrder_below f b.rep
        ((mul_eq_zero.mp reduced).resolve_left (pow_ne_zero _ na)) (by
          intro high
          apply low
          change pointOrderAtLeast f (red ∘ model.x z) m
          rw [eq,pointOrderAtLeast_smul_iff f fh b.rep a na]
          exact high)
      exact lowMultiplicity_classEquation model hom aOne bTwo degree red Ideal.Quotient.mk_surjective (by rwa [ker])
        (by rwa [ker]) b.rep b.rep_ne_zero pos (cutoff μ below) order exactOrder (fibre b)
        (fun p hp ↦ (finite.mem_toFinset.mp (Finset.mem_filter.mp hp).1).1)
        (fun p hp ↦ scale p b (Finset.mem_filter.mp hp).2)
    · refine ⟨MvPolynomial.X 0^(δ-1),pow_ne_zero _ (X_ne_zero _),?_,fun p h ↦ (nonempty ⟨p,h⟩).elim⟩
      simpa only [mul_one,one_mul] using (isHomogeneous_X K (0 : Fin 3)).pow (δ-1)
  choose eqs ne degrees cover using cut
  let cuts := Finset.univ.image eqs
  have q : Fintype.card k=P.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have card := planeInterpolation_residueClasses k
  rw [Nat.card_eq_fintype_card,q] at card
  refine ⟨cuts,Finset.card_image_le.trans (by simpa only [Finset.card_univ] using card.le),?_,?_⟩
  · rintro G hG
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hG
    exact ⟨ne b,degrees b⟩
  · intro p hp
    exact ⟨eqs (proj p),Finset.mem_image_of_mem eqs (Finset.mem_univ _),cover _ _
      (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr hp,rfl⟩)⟩

end DimensionGrowth
