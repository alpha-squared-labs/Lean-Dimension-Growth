/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopSupport
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! On the affine model sD(t)=1 of the regular parameter plane, the
completed-square phase is the polynomial sN(t). This surface is integral
of dimension two even when D has repeated roots. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

def inverseDetEquation (P : Pencil k 6) : Poly k 3 :=
  rename Fin.succ (pencilPolynomial P).det*X 0-1

def inverseDetSurface (P : Pencil k 6) : Set (Vec k 3) :=
  zeroLocus k (Ideal.span {inverseDetEquation P})

def regularPhasePolynomial (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) : Poly k 3 :=
  rename Fin.succ (pencilNumerator P v l)*X 0

private theorem inverseDetEquation_irreducible (P : Pencil k 6) (reg : P.regular) :
    Irreducible (inverseDetEquation P) := by
  let e := finSuccEquiv k 2
  apply (MulEquiv.irreducible_iff e.toMulEquiv).mp
  change Irreducible (finSuccEquiv k 2 (rename Fin.succ (pencilPolynomial P).det*X 0-1))
  rw [map_sub,map_one,map_mul,projectionTail_rename,finSuccEquiv_X_zero,sub_eq_add_neg,
    ←Polynomial.C_1,←map_neg]
  exact Polynomial.irreducible_C_mul_X_add_C (determinant_nonzero P reg) (isUnit_one.neg.isRelPrime_right)

private theorem inverseDet_mem (P : Pencil k 6) (z : Vec k 3) :
    z∈inverseDetSurface P ↔ eval z (inverseDetEquation P)=0 := by
  constructor
  · exact fun inside ↦ inside _ (Ideal.mem_span_singleton_self _)
  · intro zero f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    change eval z (inverseDetEquation P*g)=0
    rw [map_mul,zero,zero_mul]

theorem inverseDetSurface_geometry [IsAlgClosed k] (P : Pencil k 6) (reg : P.regular) :
    complexity (inverseDetSurface P) 11 ∧ topComponent (inverseDetSurface P) (inverseDetSurface P) 2 := by
  let f := inverseDetEquation P
  let I := Ideal.span ({f} : Set (Poly k 3))
  have irr := inverseDetEquation_irreducible P reg
  let : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have van : vanishingIdeal k (inverseDetSurface P)=I := IsPrime.vanishingIdeal_zeroLocus I
  have closed : algebraicSet (inverseDetSurface P) := by rw [algebraicSet,van]; rfl
  have degree : f.totalDegree≤7 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans (determinant_homogeneous P).totalDegree_le) (totalDegree_X _).le)) (by simp))
  let U : Chart k 3 := ⟨[f],[]⟩
  have cu : U.bounded 7 := by simp [U,Chart.bounded,degree]
  have same : U.carrier=inverseDetSurface P := by ext z; rw [inverseDet_mem]; simp [U,Chart.carrier,f]
  have sum : affineDim (inverseDetSurface P)+1=3 := by
    rw [affineDim,van]
    have hyp := affineHypersurface_dimension f irr.ne_zero irr.not_isUnit
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at hyp
    exact hyp.trans (by norm_num)
  have dim : affineDim (inverseDetSurface P)=2 := ENat.WithBot.add_one_cancel.mp sum
  exact ⟨same ▸ Chart.complexity_carrier cu,closed,van ▸ inferInstance,dim,zeroLocus_vanishingIdeal_le _⟩

/-- The inverse determinant coordinate is uniquely fixed at each regular
parameter. Its marked polynomial gives the actual rational phase there. -/
theorem inverseDetSurface_phase (P : Pencil k 6) (v : Vec k 6) (l t : Vec k 2) (s : k) :
    let z := Fin.cons s t
    (z∈inverseDetSurface P ↔ (P.matrix t).det≠0 ∧ s=(P.matrix t).det⁻¹) ∧
    (z∈inverseDetSurface P → eval z (regularPhasePolynomial P v l)=pencilPhase P v l t) := by
  intro z
  have tail : z ∘ Fin.succ=t := funext fun i ↦ Fin.cons_succ .. 
  have eq : z∈inverseDetSurface P ↔ (P.matrix t).det*s=1 := by
    rw [inverseDet_mem,inverseDetEquation,map_sub,map_mul,eval_rename,tail,determinant_eval,eval_X,map_one,sub_eq_zero]
    rfl
  have inv : (P.matrix t).det*s=1 ↔ (P.matrix t).det≠0 ∧ s=(P.matrix t).det⁻¹ := by
    constructor
    · intro pair
      have nd : (P.matrix t).det≠0 := left_ne_zero_of_mul (pair ▸ one_ne_zero)
      exact ⟨nd,by apply mul_left_cancel₀ nd; rw [pair,mul_inv_cancel₀ nd]⟩
    · rintro ⟨nd,rfl⟩
      exact mul_inv_cancel₀ nd
  refine ⟨eq.trans inv,?_⟩
  intro m
  obtain ⟨nd,rfl⟩ := (eq.trans inv).mp m
  have phase := (Pencil.graphDegrees k P v l).2.2.2 t (by rwa [determinant_eval]) (pencilPhase P v l t)
  have exactVal := phase.mp rfl
  rw [determinant_eval] at exactVal
  rw [regularPhasePolynomial,map_mul,eval_X,eval_rename,tail,←exactVal]
  change (P.matrix t).det*pencilPhase P v l t*(P.matrix t).det⁻¹=_
  field_simp

/-- Constancy on the original determinant open is equality to the
same scalar in the coordinate ring of the affine model. -/
theorem regularPhase_constant_iff (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) (c : k) :
    let I := vanishingIdeal k (inverseDetSurface P)
    (∀ t,(P.matrix t).det≠0 → pencilPhase P v l t=c) ↔
      Ideal.Quotient.mk I (regularPhasePolynomial P v l)=Ideal.Quotient.mk I (C c) := by
  intro I
  rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff]
  constructor
  · intro const x hx
    have test := inverseDetSurface_phase P v l (Fin.tail x) (x 0)
    dsimp only at test
    rw [Fin.cons_self_tail] at test
    change eval x (regularPhasePolynomial P v l-C c)=0
    rw [map_sub,eval_C,test.2 hx,const _ (test.1.mp hx).1,sub_self]
  · intro vanish t dt
    let z : Vec k 3 := Fin.cons (P.matrix t).det⁻¹ t
    have test := inverseDetSurface_phase P v l t (P.matrix t).det⁻¹
    have on : z∈inverseDetSurface P := test.1.mpr ⟨dt,rfl⟩
    have zero := vanish z on
    change eval z (regularPhasePolynomial P v l-C c)=0 at zero
    rw [map_sub,eval_C,sub_eq_zero] at zero
    exact (test.2 on).symm.trans zero

/-- Uniform Artin–Schreier irreducibility for the actual completed-square
phase on the regular pencil. It survives every generic component of the
quadratic Kummer cover, for every additive character and scalar shift. -/
theorem regularPhase_quadraticCover :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
      p₀<p → ∀ (P : Pencil k 6) (_reg : P.regular) (v : Vec k 6) (l : Vec k 2),
      (¬∃ c : k,∀ t,(P.matrix t).det≠0 → pencilPhase P v l t=c) →
      QuadraticCoverPhaseIrreducible p (inverseDetSurface P) (regularPhasePolynomial P v l) := by
  obtain ⟨a,uniform⟩ := fourierPhase_uniformGeometricComponent 3 2 11 10
  refine ⟨max 2 a,?_⟩
  intro k _ _ p _ _ large P reg v l different
  obtain ⟨size,top⟩ := inverseDetSurface_geometry P reg
  have deg := (Pencil.graphDegrees k P v l).2.2.1
  have low : (regularPhasePolynomial P v l).totalDegree≤10 := (totalDegree_mul ..).trans
    (Nat.add_le_add ((totalDegree_rename_le ..).trans deg) (totalDegree_X _).le)
  let z (t : Vec k 2) : Vec k 3 := Fin.cons (P.matrix t).det⁻¹ t
  have mem (t : Vec k 2) (nd : (P.matrix t).det≠0) : z t∈inverseDetSurface P :=
    (inverseDetSurface_phase P v l t _).1.mpr ⟨nd,rfl⟩
  have ev (t : Vec k 2) (nd : (P.matrix t).det≠0) : eval (z t) (regularPhasePolynomial P v l)=pencilPhase P v l t :=
    (inverseDetSurface_phase P v l t _).2 (mem t nd)
  have nonconstant : ∃ x∈inverseDetSurface P,∃ y∈inverseDetSurface P,
      eval x (regularPhasePolynomial P v l)≠eval y (regularPhasePolynomial P v l) := by
    by_contra! same
    obtain ⟨s,rs⟩ := reg
    exact different ⟨pencilPhase P v l s,fun t rt ↦ (ev t rt).symm.trans ((same _ (mem t rt) _ (mem s rs)).trans (ev s rs))⟩
  have irr := uniform k p ((le_max_right 2 a).trans_lt large) _ _ _ size top.2.2.1 top low nonconstant
  intro F E _ _ _ _ _ _ _ _ degree u c nz
  let : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  exact fourierPhase_primeToDegree (irr F u c nz)
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos (degree.trans_lt ((le_max_left 2 a).trans_lt large)))

/-- A constant phase already becomes zero after an affine scalar twist.
This conversely characterizes the generic-cover obstruction. -/
theorem regularPhase_notCover_of_constant [IsAlgClosed k] {p : ℕ} (hp : 1<p)
    (P : Pencil k 6) (reg : P.regular) (v : Vec k 6) (l : Vec k 2) (c : k)
    (flat : ∀ t,(P.matrix t).det≠0 → pencilPhase P v l t=c) :
    ¬QuadraticCoverPhaseIrreducible p (inverseDetSurface P) (regularPhasePolynomial P v l) := by
  let I := vanishingIdeal k (inverseDetSurface P)
  let : I.IsPrime := (inverseDetSurface_geometry P reg).2.2.1
  let A := Poly k 3 ⧸ I
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k 3 ⧸ I))
  let F := FractionRing A
  let : Algebra k F := OreLocalization.instAlgebra
  intro all
  have ir := all F F (by simp) 1 (-c) one_ne_zero
  have scalar : algebraMap A F (Ideal.Quotient.mk I (regularPhasePolynomial P v l))=algebraMap k F c := by
    rw [(regularPhase_constant_iff P v l c).mp flat]
    exact (IsScalarTower.algebraMap_apply k A F c).symm
  change Irreducible ((Polynomial.X : Polynomial F)^p-Polynomial.X-Polynomial.C
    (algebraMap F F (algebraMap k F 1*(algebraMap A F (Ideal.Quotient.mk I (regularPhasePolynomial P v l)))+algebraMap k F (-c)))) at ir
  rw [scalar,map_one,one_mul,map_neg,add_neg_cancel,map_zero,map_zero,sub_zero] at ir
  have root : (Polynomial.X^p-Polynomial.X : Polynomial F).IsRoot 0 := by simp [Polynomial.IsRoot,zero_pow (by omega : p≠0)]
  have degree := Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_eq_one_of_irreducible_of_root ir root)
  rw [Polynomial.natDegree_X_pow_sub_X hp] at degree
  exact hp.ne' degree

/-- The determinant is a unit on this surface. In odd characteristic
its square root defines an actual finite free étale algebra of rank two. -/
theorem determinantKummer_etale [IsAlgClosed k] [NeZero (2:k)] (P : Pencil k 6) (reg : P.regular) :
    let I := vanishingIdeal k (inverseDetSurface P)
    let A := Poly k 3 ⧸ I
    let d : A := Ideal.Quotient.mk I (rename Fin.succ (pencilPolynomial P).det)
    let q := (Polynomial.X : Polynomial A)^2-Polynomial.C d
    IsUnit d ∧ Algebra.Etale A (AdjoinRoot q) ∧ Module.Free A (AdjoinRoot q) ∧
      finrank A (AdjoinRoot q)=2 := by
  intro I A d q
  let : I.IsPrime := (inverseDetSurface_geometry P reg).2.2.1
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k 3 ⧸ I))
  have unit : IsUnit d := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk I (X 0),?_⟩
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk I _*Ideal.Quotient.mk I _-1=0
    rw [←map_mul,←(Ideal.Quotient.mk I).map_one,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact fun x hx ↦ (inverseDet_mem P x).mp hx
  have two : IsUnit (2:A) := by simpa only [map_ofNat] using ((NeZero.ne (2:k)).isUnit.map (algebraMap k A))
  have sep : q.Separable := Polynomial.separable_X_pow_sub_C_unit unit.unit (by simpa using two)
  have monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  refine ⟨unit,monic.etale_adjoinRoot_iff.mpr sep,monic.free_adjoinRoot,?_⟩
  rw [(AdjoinRoot.powerBasis' monic).finrank,AdjoinRoot.powerBasis'_dim,Polynomial.natDegree_X_pow_sub_C]

/-- Every irreducible factor of the actual generic Kummer equation
y²=D produces a component field of degree at most two. The conclusion
covers a split determinant and a repeated determinant. -/
theorem regularPhase_kummerFactors {p : ℕ} (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2)
    (irreduciblePhase : QuadraticCoverPhaseIrreducible p (inverseDetSurface P) (regularPhasePolynomial P v l)) :
    let I := vanishingIdeal k (inverseDetSurface P)
    let A := Poly k 3 ⧸ I
    ∀ (F : Type) [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F],
    let d : F := algebraMap A F (Ideal.Quotient.mk I (rename Fin.succ (pencilPolynomial P).det))
    ∀ (q : Polynomial F), Irreducible q → q∣((Polynomial.X : Polynomial F)^2-Polynomial.C d) →
    ∀ (u c : k),u≠0 → Irreducible ((Polynomial.X : Polynomial (AdjoinRoot q))^p-Polynomial.X-
      Polynomial.C (algebraMap F (AdjoinRoot q) (algebraMap k F u *
        algebraMap A F (Ideal.Quotient.mk I (regularPhasePolynomial P v l))+algebraMap k F c))) := by
  intro I A F _ _ _ _ _ d q irr factor u c nz
  let : Fact (Irreducible q) := ⟨irr⟩
  let basis := AdjoinRoot.powerBasis irr.ne_zero
  let : FiniteDimensional F (AdjoinRoot q) := Module.Finite.of_basis basis.basis
  have deg : finrank F (AdjoinRoot q)≤2 := by
    rw [basis.finrank,AdjoinRoot.powerBasis_dim]
    simpa only [Polynomial.natDegree_X_pow_sub_C] using
      Polynomial.natDegree_le_of_dvd factor (Polynomial.X_pow_sub_C_ne_zero (by decide : 0<2) d)
  exact irreduciblePhase F (AdjoinRoot q) deg u c nz

/-- For the actual gradient-translated pencil frequencies, at most two
geometric scales outside the codimension-six chart can fail the generic
quadratic-cover test. -/
theorem regularPhase_exceptionalCoverScales :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)] (p : ℕ) [Fact p.Prime] [CharP k p],
      p₀<p → ∀ (P : Pencil k 6) (_reg : P.regular) (F : Poly k 8) (t u : Vec k 2),
      (P.matrix t).det≠0 → (P.matrix u).det≠0 → ∀ (h w : Vec k 8),
      Fin.append h w∉(topRegularChart P F t u).carrier →
        {r : k | ¬QuadraticCoverPhaseIrreducible p (inverseDetSurface P)
          (regularPhasePolynomial P (front (n:=2) (w+r • gradientAt F h))
            (back (m:=6) (w+r • gradientAt F h)))}.encard≤2 := by
  obtain ⟨cutoff,exclude⟩ := regularPhase_quadraticCover
  refine ⟨cutoff,?_⟩
  intro k _ _ _ p _ _ large P reg F t u dt du h w away
  apply (Set.encard_mono ?_).trans (constantPhaseScales_count P F t u dt du h w away)
  intro r failure
  by_contra nonconstant
  exact failure (exclude k p large P reg _ _ nonconstant)

end DimensionGrowth.SixRegular
