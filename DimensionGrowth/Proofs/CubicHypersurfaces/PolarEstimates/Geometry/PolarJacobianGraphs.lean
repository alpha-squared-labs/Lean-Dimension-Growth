/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGraphTransversality
public import DimensionGrowth.Statements.Analytic
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Jacobian rank, the singular locus of a quadratic-cubic intersection,
and the expected dimension of the two actual equations on a graph. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

private theorem pairRank (Q F : Poly k n) (x : Vec k n) :
    (jacobian ![Q,F] x).rank<2 ↔ gradientAt F x=0 ∨ ∃ c : k, gradientAt Q x=c • gradientAt F x := by
  let M := jacobian (![Q,F] : Fin 2 → Poly k n) x
  have criterion : M.rank<2 ↔ ¬LinearIndependent k M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,M.finrank_span_range_row,Fintype.card_fin]
    have cap := M.rank_le_card_height
    simp only [Fintype.card_fin] at cap
    omega
  rw [show jacobian ![Q,F] x=M from rfl,criterion,linearIndependent_fin2]
  change ¬ (gradientAt F x≠0 ∧ ∀ c : k,c • gradientAt F x≠gradientAt Q x) ↔ _ 
  push Not
  constructor
  · intro h
    by_cases z : gradientAt F x=0
    · exact Or.inl z
    obtain ⟨c,eq⟩ := h z
    exact Or.inr ⟨c,eq.symm⟩
  · rintro (z|⟨c,eq⟩) nz
    · exact (nz z).elim
    · exact ⟨c,eq.symm⟩

/-- The two gradients are dependent exactly when all their two-row minors vanish. -/
theorem pairRank_minors (Q F : Poly k n) (x : Vec k n) :
    (jacobian ![Q,F] x).rank<2 ↔ ∀ i j, gradientAt Q x i * gradientAt F x j -
      gradientAt Q x j * gradientAt F x i=0 := by
  rw [pairRank]
  constructor
  · rintro (z|⟨c,z⟩) i j
    · simp [z]
    · simp only [z,Pi.smul_apply,smul_eq_mul];ring
  · intro van
    by_cases z : gradientAt F x=0
    · exact Or.inl z
    obtain ⟨j,hj⟩ : ∃ j,gradientAt F x j≠0 := by by_contra! all;exact z (funext all)
    refine Or.inr ⟨gradientAt Q x j / gradientAt F x j,funext fun i ↦ ?_⟩
    change gradientAt Q x i=gradientAt Q x j / gradientAt F x j * gradientAt F x i
    field_simp
    linear_combination van i j

def gradientMinor (Q F : Poly k n) (a : Fin (n*n)) : Poly k n :=
  let p := finProdFinEquiv.symm a
  pderiv p.1 Q*pderiv p.2 F-pderiv p.2 Q*pderiv p.1 F

def pairSingularChart (Q F : Poly k n) : Chart k n :=
  ⟨Q :: F :: List.ofFn (gradientMinor Q F),[]⟩

theorem pairSingularChart_carrier (Q F : Poly k n) :
    (pairSingularChart Q F).carrier=singularCI ![Q,F] := by
  ext x
  have minors : (∀ a,eval x (gradientMinor Q F a)=0) ↔ (jacobian ![Q,F] x).rank<2 := by
    rw [pairRank_minors]
    constructor
    · intro h i j
      simpa [gradientMinor,gradientAt] using h (finProdFinEquiv (i,j))
    · intro h a
      simpa [gradientMinor,gradientAt] using h (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  simp [pairSingularChart,Chart.carrier,singularCI,Fin.forall_fin_succ,minors,and_assoc]

theorem pairSingularChart_bounded {Q F : Poly k n} (quad : Q.totalDegree≤2) (cubic : F.totalDegree≤3) :
    (pairSingularChart Q F).bounded (n*n+3) := by
  refine ⟨by simp [pairSingularChart],?_⟩
  intro f hf
  simp only [pairSingularChart,List.append_nil,List.mem_cons,List.mem_ofFn] at hf
  rcases hf with rfl|rfl|⟨a,rfl⟩
  · exact quad.trans (by omega)
  · exact cubic.trans (by omega)
  have dq (i) : (pderiv i Q).totalDegree≤1 := (totalDegree_pderiv_le ..).trans (by omega)
  have df (i) : (pderiv i F).totalDegree≤2 := (totalDegree_pderiv_le ..).trans (by omega)
  have prod (i j) : (pderiv i Q*pderiv j F).totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add (dq i) (df j))
  exact (totalDegree_sub ..).trans ((max_le (prod ..) (prod ..)).trans (by omega))

theorem pairSingular_zeroDim_smooth [Infinite k] {Q F : Poly k n} (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (dim : dimAtMost (singularCI ![Q,F]) 0) : singularCI ![Q,F] ⊆ {0} := by
  intro x hx
  change x=0
  by_contra nz
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! all;exact nz (funext all)
  apply puncturedLine_positiveDim _ x i hi _ dim
  intro a na
  refine ⟨?_,(pairRank_minors ..).mpr ?_⟩
  · intro i
    fin_cases i
    · exact (quad.eval_smul a x).trans (by rw [show eval x Q=0 from hx.1 0,mul_zero])
    · exact (cubic.eval_smul a x).trans (by rw [show eval x F=0 from hx.1 1,mul_zero])
  · intro i j
    have q (i) : gradientAt Q (a • x) i = a*gradientAt Q x i := by
      simpa only [gradientAt,pow_one] using (show (pderiv i Q).IsHomogeneous 1 from quad.pderiv).eval_smul a x
    rw [q,q,cubicGradient_smul cubic]
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination a^3 * (pairRank_minors Q F x).mp hx.2 i j

private theorem equations_lower [IsAlgClosed k] (E : List (Poly k n)) (van : ∀ f∈E,eval 0 f=0) :
    (n : WithBot ℕ∞) ≤ affineDim {x | ∀ f∈E, eval x f=0} + E.length := by
  let O := vanishingIdeal k ({0} : Set (Vec k n))
  obtain ⟨P,prime,_,cuts,lower⟩ := successiveCuts_dimension O E (fun f hf ↦
    (mem_vanishingIdeal_singleton_iff _ _).mpr (van f hf)) ⊥ Ideal.isPrime_bot bot_le
  have sub : zeroLocus k P ⊆ {x | ∀ f∈E,eval x f=0} := fun _ hx f hf ↦ hx f (cuts f hf)
  have eq : affineDim (zeroLocus k P)=ringKrullDim (Poly k n ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin,←eq] at lower
  exact lower.trans (add_le_add_left (affineDim_mono sub) _)

/-- Small cubic singular locus and a nonzero quadratic already imply proper
intersection over the algebraic closure, also in positive characteristic. -/
theorem polarPair_ambientDimension [IsAlgClosed k] {F Q : Poly k n} {s : ℕ}
    (cubic : F.IsHomogeneous 3) (quad : Q.IsHomogeneous 2) (qn : Q≠0)
    (space : s+2<n) (dim : dimAtMost (singularCone F) s) :
    F≠0 ∧ dimAtMost {x | eval x Q=0 ∧ eval x F=0} (n-2:ℕ) := by
  have upper := affineDim_le_of_dimAtMost dim
  have nz : F≠0 := by
    rintro rfl
    have eq : singularCone (0:Poly k n)=Set.univ := by ext x;simp [singularCone]
    rw [eq,affineDim_univ] at upper
    have : n≤s := by exact_mod_cast upper
    omega
  have irr : Irreducible F := by
    by_contra red
    obtain ⟨L,H,lin,hom,_,eq⟩ := linearQuadricProduct cubic nz red
    have origin : eval 0 L=0 ∧ eval 0 H=0 := by
      rw [eval_zero]
      exact ⟨lin.coeff_eq_zero (by simp),hom.coeff_eq_zero (by simp)⟩
    have low := equations_lower [L,H] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] using origin)
    have sub : {x | ∀ f∈[L,H],eval x f=0} ⊆ singularCone F := by
      intro x hx
      have a := hx L (by simp)
      have b := hx H (by simp)
      simp [singularCone,eq,a,b]
    have lim : (n:WithBot ℕ∞)≤(s:WithBot ℕ∞)+2 := by
      apply le_trans _ (add_le_add_left ((affineDim_mono sub).trans upper) 2)
      simpa using low
    have : n≤s+2 := by exact_mod_cast lim
    omega
  refine ⟨nz,?_⟩
  let Z := {x | eval x Q=0 ∧ eval x F=0}
  rcases Z.eq_empty_or_nonempty with empty|nonempty
  · exact Or.inl empty
  obtain ⟨d,eq,le⟩ := properIntersection_dimension F Q irr (fun divides ↦ by
    have deg := totalDegree_le_of_dvd_of_isDomain divides qn
    rw [cubic.totalDegree nz,quad.totalDegree qn] at deg
    omega) Z nonempty (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.1)
  exact Or.inr ⟨d,eq,by omega⟩

/-- Two cuts through the origin with upper dimension m-2 have precisely
that dimension, and each equation is nonzero. -/
theorem pairSection_expectedDimension [IsAlgClosed k] {Q F : Poly k m} (m₂ : 2≤m)
    (q0 : eval 0 Q=0) (f0 : eval 0 F=0) (dim : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (m-2:ℕ)) :
    Q≠0 ∧ F≠0 ∧ affineDim {x | eval x Q=0 ∧ eval x F=0}=↑(m-2) := by
  let S := {x | eval x Q=0 ∧ eval x F=0}
  have lower : (m:WithBot ℕ∞) ≤ affineDim S+2 := by
    simpa [S] using equations_lower [Q,F] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] using (And.intro q0 f0))
  obtain empty | ⟨d,ed,cap⟩ := dim
  · exact ((Set.not_nonempty_iff_eq_empty.mpr empty) ⟨0,q0,f0⟩).elim
  change affineDim S=↑d at ed
  rw [ed] at lower
  have le : m≤d+2 := by exact_mod_cast lower
  have final : affineDim S=↑(m-2) := ed.trans (by exact_mod_cast (show d=m-2 by omega))
  have impossible (G : Poly k m) (zero : eval 0 G=0) (eq : S={x | eval x G=0}) : False := by
    have one : (m:WithBot ℕ∞) ≤ affineDim S+1 := by
      rw [eq];simpa using equations_lower [G] (by simpa only [List.forall_mem_singleton] using zero)
    rw [ed] at one
    have : m≤d+1 := by exact_mod_cast one
    omega
  exact ⟨fun eq ↦ impossible F f0 (by simp [S,eq]),fun eq ↦ impossible Q q0 (by simp [S,eq]),final⟩

/-- A singular point on a graph with smooth cubic restriction must map
to a singular point of the ambient pair when the mixed conormal test holds. -/
theorem pairSection_singularMapsTo {r s : ℕ} (Q F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n)
    (W : Vec k (r*s)) (cubic : F.IsHomogeneous 3)
    (smooth : singularCone (linearPullback (chartSectionMap e W) F) ⊆ {0})
    (regular : ∀ x∈chartSection e W, x≠0 → eval x Q=0 → eval x F=0 → ∀ c : k,
      chartInHyperplane e W (gradientAt Q x+c • gradientAt F x) → gradientAt Q x+c • gradientAt F x=0) :
    let L := chartSectionMap e W
    Set.MapsTo L (singularCI ![linearPullback L Q,linearPullback L F]) (singularCI ![Q,F] ∩ chartSection e W) := by
  intro L y hy
  let x := L y
  have mem : x∈chartSection e W := chartVector_mem e W y
  have qx : eval x Q=0 := (eval_linearPullback L y Q).symm.trans (hy.1 0)
  have fx : eval x F=0 := (eval_linearPullback L y F).symm.trans (hy.1 1)
  refine ⟨⟨by simpa [Fin.forall_fin_succ] using And.intro qx fx,(pairRank ..).mpr ?_⟩,mem⟩
  by_cases zero : x=0
  · left
    funext j
    change eval x (pderiv j F)=0
    rw [zero,eval_zero]
    exact (show (pderiv j F).IsHomogeneous 2 from cubic.pderiv).coeff_eq_zero (by simp)
  have ny : y≠0 := fun z ↦ zero ((congrArg L z).trans L.map_zero)
  have nf : gradientAt (linearPullback L F) y≠0 := fun z ↦ ny (smooth ⟨hy.1 1,fun i ↦ congrFun z i⟩)
  obtain ⟨c,eq⟩ := ((pairRank ..).mp hy.2).resolve_left nf
  have tang : chartInHyperplane e W (gradientAt Q x + (-c) • gradientAt F x) := by
    apply (chartInHyperplane_iff ..).mpr
    intro z hz
    obtain ⟨v,rfl⟩ := (chartSectionMap_range e W).ge hz
    have pull (G : Poly k n) : dot (L v) (gradientAt G x)=dot v (gradientAt (linearPullback L G) y) := by
      rw [←eval_polar_eq_dot_gradient,←eval_linearPullback L y,←polar_linearPullback,eval_polar_eq_dot_gradient]
    change (L v) ⬝ᵥ (gradientAt Q x + (-c) • gradientAt F x)=0
    rw [dotProduct_add,dotProduct_smul,show (L v) ⬝ᵥ gradientAt Q x = _ from pull Q,
      show (L v) ⬝ᵥ gradientAt F x = _ from pull F,eq]
    change v ⬝ᵥ (c • gradientAt (linearPullback L F) y) + (-c) • (v ⬝ᵥ gradientAt (linearPullback L F) y)=0
    rw [dotProduct_smul,neg_smul,add_neg_cancel]
  have van := regular x mem zero qx fx (-c) tang
  exact Or.inr ⟨c,by simpa [neg_smul] using eq_neg_of_add_eq_zero_left van⟩

end DimensionGrowth
