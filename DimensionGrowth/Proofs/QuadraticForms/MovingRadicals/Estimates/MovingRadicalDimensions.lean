/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.SymmetricPencilConstantRank
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalSpan
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The dimension bounds for a moving pencil in the count for pencils with moving radicals. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

/-- In an effective presentation the common radical injects into the
space of binary quadratic outputs, which has dimension three. -/
theorem commonRadical_finrank_le_three (P : Pencil k m) {F : Poly k n}
    (eff : effective F = m+2) (model : P.hasModel F) : finrank k P.commonRadical ≤ 3 := by
  let Q := homogeneousSubmodule (Fin 2) k 2
  let L := (Fintype.linearCombination k (fun i : Fin m ↦ (⟨P.b i,P.bquad i⟩ : Q))).comp
    P.commonRadical.subtype
  have injective : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    apply Subtype.ext
    by_contra ne
    have eq := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    apply P.commonRadical_output_ne_zero eff model x x.property ne
    simpa only [L, LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero] using eq
  have bound := LinearMap.finrank_le_finrank_of_injective injective
  rw [show finrank k Q = 3 from by
    rw [show Q = _ from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,
      Nat.multichoose_eq]; decide] at bound
  exact bound

/-- In arbitrary tangential dimension a maximal member has rank at least
four. For its kernel dimension `h=f+g` and the span of all maximal
kernels one has `g>0`, `f+2g≤w` and `2g≤r`. -/
theorem movingRadical_dimensions [IsAlgClosed k] (P : Pencil k m)
    (minimum : P.minRank 3) (moving : ¬P.regularModRadical) :
    ∃ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧
      let r := (P.matrix p).rank
      let f := finrank k P.commonRadical
      let g := m-r-f
      4 ≤ r ∧ 0 < g ∧ r+f+g = m ∧ f+2*g ≤ finrank k P.maximalRadicalSpan ∧ 2*g ≤ r := by
  obtain ⟨p,q,indep,same,maximum⟩ := P.independentMaximalMembers minimum
  have np : p ≠ 0 := fun z ↦ indep (by simp [z])
  have maxq t := (maximum t).trans_eq same
  let U := (P.matrix p).mulVecLin.ker
  let V := (P.matrix q).mulVecLin.ker
  let W := P.maximalRadicalSpan
  have inter : U ⊓ V = P.commonRadical := (P.maximalKernelPair p q indep same maximum).1
  have strict : P.commonRadical < U := lt_of_le_of_ne (inter ▸ inf_le_left) fun eq ↦
    moving ⟨p,np,fun x ↦ by
      change x ∈ U ↔ ∀ u, x ∈ (P.matrix u).mulVecLin.ker
      rw [←eq,commonRadical,Submodule.mem_iInf]⟩
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  have uw : U ≤ W := P.kernel_le_maximalRadicalSpan p maximum
  have lower := Submodule.finrank_mono (sup_le uw (P.kernel_le_maximalRadicalSpan q maxq))
  have sum := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [inter] at sum
  have upper := isotropicSpace_radical_dimension (P.matrix p) ((P.sym₀.smul _).add (P.sym₁.smul _)) W
    (fun x hx ↦ P.maximalRadicalSpan_isotropic minimum p x x hx hx)
  rw [show W ⊓ (P.matrix p).mulVecLin.ker = U from inf_eq_right.mpr uw] at upper
  have dp := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have dq := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dp dq
  rw [←same] at dq
  change (P.matrix p).rank + finrank k U = m at dp
  change (P.matrix p).rank + finrank k V = m at dq
  have four : 4 ≤ (P.matrix p).rank := by
    by_contra! low
    have constant (t : Vec k 2) (nz : t≠0) : (P.matrix t).rank=3 :=
      (minimum t nz).antisymm' (by have := maximum t; omega)
    exact (by decide : ¬Even 3) (P.constantRank_even constant)
  have arithmetic {r f u v s w : ℕ} (a : r+u=m) (b : r+v=m) (c : f<u)
      (d : s+f=u+v) (e : s≤w) (h : 2*w≤m+u) :
      0<m-r-f ∧ r+f+(m-r-f)=m ∧ f+2*(m-r-f)≤w ∧ 2*(m-r-f)≤r := by omega
  exact ⟨p,maximum,four,arithmetic dp dq lt sum lower upper⟩

/-- The numerical margins for the single transform follow from the
actual pencil dimensions. In particular a zero common radical forces
generic rank at least five already at seven tangential coordinates. -/
theorem movingRadical_singleTransformRanks [IsAlgClosed k] (P : Pencil k m) {F : Poly k n}
    (eff : effective F = m+2) (model : P.hasModel F) (large : 7≤m)
    (minimum : P.minRank 3) (moving : ¬P.regularModRadical) :
    ∃ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧
      let r := (P.matrix p).rank
      let f := finrank k P.commonRadical
      4≤r ∧ f≤3 ∧ (f=0 → 5≤r ∧ m+8≤3*r) ∧ (0<f → m+2≤3*r) := by
  obtain ⟨p,maximum,four,pos,split,_,twice⟩ := P.movingRadical_dimensions minimum moving
  have three := P.commonRadical_finrank_le_three eff model
  exact ⟨p,maximum,four,three,by omega,by omega⟩

omit [CharZero k] in
/-- Even on a rank-drop direction, the actual displacement
`2 M(p)d + b(p)` realizes exactly the linear forms on `ker M(q)`
with the prescribed restriction to the common radical. -/
theorem transverseRadical_displacement [NeZero (2:k)] (P : Pencil k m) (p q : Vec k 2)
    (independent : p 0*q 1-p 1*q 0 ≠ 0)
    (L : Dual k (P.matrix q).mulVecLin.ker) :
    (∃ d : Vec k m, ∀ x : (P.matrix q).mulVecLin.ker,
      dot ((2:k) • ((P.matrix p) *ᵥ d) + fun i ↦ eval p (P.b i)) x = L x) ↔
    ∀ x : (P.matrix q).mulVecLin.ker, (x : Vec k m) ∈ P.commonRadical →
      L x = dot (fun i ↦ eval p (P.b i)) x := by
  let R := (P.matrix q).mulVecLin.ker
  let T := (P.matrix p).mulVecLin.comp R.subtype
  let b : Vec k m := fun i ↦ eval p (P.b i)
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have pairing (x : R) (d : Vec k m) :
      dot ((2:k) • ((P.matrix p) *ᵥ d) + b) x = 2 * (d ⬝ᵥ T x) + dot b x := by
    change ((2:k) • ((P.matrix p) *ᵥ d) + b) ⬝ᵥ x.val = _
    rw [add_dotProduct,smul_dotProduct,dotProduct_comm ((P.matrix p) *ᵥ d),
      sym.dotProduct_mulVec_comm]
    rfl
  have kernel (x : R) : x∈T.ker ↔ (x : Vec k m) ∈ P.commonRadical := by
    rw [commonRadical,Submodule.mem_iInf]
    constructor
    · intro hx t
      obtain ⟨a,c,rfl⟩ := parameterCoordinates p q independent t
      change (P.matrix _) *ᵥ (x:Vec k m) = 0
      rw [P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,
        show (P.matrix p) *ᵥ x.val=0 from hx,show (P.matrix q) *ᵥ x.val=0 from x.property]
      simp
    · exact fun h ↦ h p
  constructor
  · rintro ⟨d,values⟩ x hx
    rw [←values,pairing,show T x=0 from (kernel x).mpr hx,dotProduct_zero,mul_zero,zero_add]
  · intro prescribed
    let B := (dotProductEquiv k (Fin m) b).comp R.subtype
    have ann : L - B ∈ T.ker.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact sub_eq_zero.mpr (prescribed x ((kernel x).mp hx))
    rw [←LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ann
    obtain ⟨z,hz⟩ := ann
    obtain ⟨d,rfl⟩ := (dotProductEquiv k (Fin m)).surjective z
    refine ⟨(2:k)⁻¹ • d,fun x ↦ ?_⟩
    rw [pairing,smul_dotProduct]
    change 2*((2:k)⁻¹*(d ⬝ᵥ T x))+dot b x=L x
    have eq : d ⬝ᵥ T x = L x - dot b x := DFunLike.congr_fun hz x
    rw [←mul_assoc,mul_inv_cancel₀ (NeZero.ne (2:k)),one_mul,eq,sub_add_cancel]

end DimensionGrowth.Pencil
