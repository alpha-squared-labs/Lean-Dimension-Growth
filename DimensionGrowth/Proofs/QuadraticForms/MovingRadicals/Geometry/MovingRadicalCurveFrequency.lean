/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import Mathlib.Algebra.MvPolynomial.Funext
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks

/-! The positive-dimensional direction fibre in the count for pencils with moving radicals forces its
frequency into the intersection of the permitted subspaces. Two independent
directions impose twice the generic kernel dimension less two when the
radical output is nonzero, and twice the kernel dimension when it vanishes. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical
variable {k : Type} [Field k] {N r : ℕ}

theorem independentOnOpen [Infinite k] (D : Poly k 2) (nd : D≠0) :
    ∃ p q : Vec k 2,eval p D≠0 ∧ eval q D≠0 ∧ p 0*q 1-p 1*q 0≠0 := by
  have pick (L : Poly k 2) (nl : L≠0) : ∃ t : Vec k 2, eval t D≠0 ∧ eval t L≠0 := by
    by_contra! none
    apply mul_ne_zero nd nl
    apply MvPolynomial.funext;intro t
    rw [map_mul,map_zero]
    by_cases z : eval t D=0
    · simp [z]
    · simp [none t z]
  obtain ⟨p,hp,p0⟩ := pick (X 0) (X_ne_zero _)
  rw [eval_X] at p0
  let L : Poly k 2 := C (p 0)*X 1-C (p 1)*X 0
  have nl : L≠0 := fun z ↦ p0 (by
    have hx := congrArg (eval (![0,1]:Vec k 2)) z
    simpa [L] using hx)
  obtain ⟨q,hq,det⟩ := pick L nl
  exact ⟨p,q,hp,hq,by simpa [L] using det⟩

/-- Frequencies compatible with every retained direction for some multiple
of the quadratic output on its radical. -/
@[expose] def curveFrequencySpace (P : Pencil k N) (keep : Vec k 2 → Prop) : Submodule k (Vec k N) :=
  ⨅ q : {q // keep q},rayFrequencySpace P q.val

private theorem kernelPair_common (P : Pencil k N) (p q : Vec k 2) (apart : p 0*q 1-p 1*q 0≠0)
    {x : Vec k N} (hp : (P.matrix p)*ᵥx=0) (hq : (P.matrix q)*ᵥx=0) : x∈P.commonRadical := by
  rw [Pencil.commonRadical,Submodule.mem_iInf]
  intro t
  obtain ⟨a,b,rfl⟩ := Pencil.parameterCoordinates p q apart t
  change (P.matrix (a • p+b • q))*ᵥx=0
  rw [P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,hp,hq,smul_zero,smul_zero,zero_add]

private theorem spanFrequencyPair (P : Pencil k N) (p q : Vec k 2) (apart : p 0*q 1-p 1*q 0≠0)
    (small : finrank k P.commonRadical≤1) (active : 0<finrank k P.commonRadical →
    ∃ a∈P.commonRadical,eval p (radicalOutput P a)≠0) : rayFrequencySpace P p⊔rayFrequencySpace P q=⊤ := by
  let W := rayFrequencySpace P p⊔rayFrequencySpace P q
  have null : coordinateAnnihilator W=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x=0
    by_contra nz
    have kP : x∈(P.matrix p).mulVecLin.ker := annihilator_sub_ker (P.matrix p) ((P.sym₀.smul _).add (P.sym₁.smul _))
      W (le_sup_left.trans (le_sup_left : rayFrequencySpace P p≤W)) hx
    have kQ : x∈(P.matrix q).mulVecLin.ker := annihilator_sub_ker (P.matrix q) ((P.sym₀.smul _).add (P.sym₁.smul _))
      W (le_sup_left.trans (le_sup_right : rayFrequencySpace P q≤W)) hx
    have cm := kernelPair_common P p q apart kP kQ
    have line : k ∙ x=P.commonRadical := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr cm)
      (by rw [finrank_span_singleton nz];exact small)
    have dim : finrank k P.commonRadical=1 := line ▸ finrank_span_singleton nz
    obtain ⟨a,ha,live⟩ := active (by omega)
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp (line ▸ ha)
    let b := fun i ↦ eval p (P.b i)
    have hb : b∈W := (le_sup_left : rayFrequencySpace P p≤W) (mem_sup_right (mem_span_singleton_self _))
    have z := (mem_coordinateAnnihilator W x).mp hx b hb
    apply live
    rw [RegularRadical.output_eval]
    change b ⬝ᵥ (c • x)=0
    rw [dotProduct_smul,dotProduct_comm b x,z,smul_zero]
  apply Submodule.eq_top_of_finrank_eq
  have dim := coordinateAnnihilator_rank W
  rw [null,finrank_bot,add_zero] at dim
  exact dim.trans (finrank_fin_fun k).symm

theorem curveFrequencySpace_rank (P : Pencil k N) (keep : Vec k 2 → Prop) (p q : Vec k 2)
    (hp : keep p) (hq : keep q) (apart : p 0*q 1-p 1*q 0≠0) (small : finrank k P.commonRadical≤1)
    (active : 0<finrank k P.commonRadical → ∃ a∈P.commonRadical,eval p (radicalOutput P a)≠0)
    (rank : ∀ t,keep t → (P.matrix t).rank=r) :
    finrank k (curveFrequencySpace P keep)+N≤2*(r+1) ∧
      ((∀ t,keep t → radicalRestriction (P.matrix t) (fun i ↦ eval t (P.b i))=0) →
        finrank k (curveFrequencySpace P keep)+N≤2*r) := by
  let A := rayFrequencySpace P p
  let B := rayFrequencySpace P q
  have sub : curveFrequencySpace P keep≤A⊓B := le_inf (iInf_le (fun i : {q // keep q} ↦ rayFrequencySpace P i.val) ⟨p,hp⟩)
    (iInf_le (fun i : {q // keep q} ↦ rayFrequencySpace P i.val) ⟨q,hq⟩)
  have le := finrank_mono sub
  have sum := finrank_sup_add_finrank_inf_eq A B
  have top : A⊔B=⊤ := spanFrequencyPair P p q apart small active
  rw [top,finrank_top,finrank_fin_fun] at sum
  have cap (t) (on : keep t) : finrank k (rayFrequencySpace P t)≤r+1 := by
    rw [rayFrequencySpace_finrank,rank _ on]; split_ifs <;> omega
  refine ⟨by have a : finrank k A≤r+1 := cap p hp;have b : finrank k B≤r+1 := cap q hq;omega,?_⟩
  intro van
  have dim (t) (on : keep t) : finrank k (rayFrequencySpace P t)=r := by
    rw [rayFrequencySpace_finrank,ite_eq_left (van t on),rank t on]
  have a : finrank k A=r := dim p hp
  have b : finrank k B=r := dim q hq
  omega

end DimensionGrowth.MovingRadical
