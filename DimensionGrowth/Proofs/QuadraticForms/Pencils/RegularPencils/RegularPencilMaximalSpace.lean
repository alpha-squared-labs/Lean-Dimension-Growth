/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.EightRegularPencilReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.Algebra.MvPolynomial.Funext

/-! Uniqueness of the tangential six-space of the effective pencil in the regular quotient count
in eight effective variables. A competing space either projects to a line in the normal plane, or
it meets the common radical and kills a nonzero binary output. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The part of a totally isotropic space in the radical is retained
in the dimension bound, including the equality case. -/
theorem isotropicSpace_radical_dimension [NeZero (2:k)] {m : ℕ} (A : Mat k m) (sym : A.IsSymm)
    (W : Submodule k (Vec k m)) (isotropic : ∀ x∈W, quad A x=0) :
    2 * finrank k W ≤ m + finrank k (W ⊓ A.mulVecLin.ker : Submodule k (Vec k m)) := by
  let L := A.mulVecLin.comp W.subtype
  have into : L.range ≤ coordinateAnnihilator W := by
    rintro _ ⟨x,rfl⟩
    apply (mem_coordinateAnnihilator W _).mpr
    intro y hy
    have sum := isotropic (x.val+y) (W.add_mem x.property hy)
    change (x.val+y) ⬝ᵥ A *ᵥ (x.val+y)=0 at sum
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
      show x.val ⬝ᵥ A *ᵥ x.val=0 from isotropic _ x.property,
      show y ⬝ᵥ A *ᵥ y=0 from isotropic _ hy,sym.dotProduct_mulVec_comm (x:=x.val) (y:=y)] at sum
    change (A *ᵥ x.val) ⬝ᵥ y=0
    rw [dotProduct_comm]
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination sum
  have dims := L.finrank_range_add_finrank_ker
  have kernel : finrank k L.ker=finrank k (W ⊓ A.mulVecLin.ker : Submodule k (Vec k m)) := by
    rw [←Submodule.finrank_map_subtype_eq W L.ker,show L=A.mulVecLin.comp W.subtype from rfl,
      LinearMap.ker_comp,Submodule.map_comap_subtype]
  have upper : finrank k L.range ≤ finrank k (coordinateAnnihilator W) := Submodule.finrank_mono into
  have dual := coordinateAnnihilator_rank W
  omega

namespace Pencil

private abbrev modelValue {m : ℕ} (P : Pencil k m) (x : Vec k m × Vec k 2) : k :=
  x.1 ⬝ᵥ P.matrix x.2 *ᵥ x.1 + (fun i ↦ eval x.2 (P.b i)) ⬝ᵥ x.1 + eval x.2 P.C

/-- If a linear space is in the cubic, its purely tangential part
is isotropic for every member in its normal projection. -/
private theorem tangent_isotropic [NeZero (2:k)] {m : ℕ} (P : Pencil k m)
    {U : Submodule k (Vec k m × Vec k 2)} (van : ∀ z∈U, modelValue P z=0)
    {x w : Vec k m} {t : Vec k 2} (base : (x,t)∈U) (dir : (w,0)∈U) :
    quad (P.matrix t) w=0 := by
  have plus := van _ (U.add_mem base dir)
  have minus := van _ (U.sub_mem base dir)
  have orig := van _ base
  simp only [modelValue,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero,
    mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub] at plus minus orig
  change w ⬝ᵥ P.matrix t *ᵥ w=0
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination plus+minus-2*orig

/-- If the full normal plane occurs in a second linear space,
every common radical direction lying in it has zero binary output. -/
private theorem tangent_output_zero [Infinite k] {m : ℕ} (P : Pencil k m)
    {U : Submodule k (Vec k m × Vec k 2)} (van : ∀ z∈U, modelValue P z=0)
    (full : ∀ t : Vec k 2, ∃ x : Vec k m, (x,t)∈U) {w : Vec k m} (dir : (w,0)∈U)
    (rad : w∈P.commonRadical) : (∑ i, w i • P.b i)=0 := by
  apply MvPolynomial.funext
  intro t
  obtain ⟨x,hx⟩ := full t
  have plus := van _ (U.add_mem hx dir)
  have orig := van _ hx
  have all : ∀ u : Vec k 2, w∈(P.matrix u).mulVecLin.ker := by
    simpa only [commonRadical,Submodule.mem_iInf] using rad
  have ker : P.matrix t *ᵥ w=0 := all t
  have sym : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  simp only [modelValue,Prod.fst_add,Prod.snd_add,add_zero,mulVec_add,ker,
    add_dotProduct,dotProduct_add,sym.dotProduct_mulVec_comm (x:=w) (y:=x),dotProduct_zero] at plus orig
  have output : (fun i ↦ eval t (P.b i)) ⬝ᵥ w=0 := by linear_combination plus-orig
  simpa [dotProduct,smul_eq_C_mul,mul_comm] using output

/-- A regular pencil modulo its common radical with at least five tangent
variables has a unique contained tangent space when each nonzero common
radical direction has a nonzero binary derivative. -/
theorem regularModRadical_space_unique [Infinite k] [NeZero (2:k)] {m : ℕ} (hm : 5≤m) (P : Pencil k m)
    (minimum : P.minRank 3) (regular : P.regularModRadical)
    (output : ∀ w∈P.commonRadical, w≠0 → (∑ i,w i • P.b i)≠0)
    (U : Submodule k (Vec k m × Vec k 2)) (large : m≤finrank k U)
    (van : ∀ z∈U, quad (P.matrix z.2) z.1 + dot (fun i ↦ eval z.2 (P.b i)) z.1 + eval z.2 P.C=0) :
    U=(LinearMap.snd k (Vec k m) (Vec k 2)).ker := by
  let N := (LinearMap.snd k (Vec k m) (Vec k 2)).comp U.subtype
  let A := (LinearMap.fst k (Vec k m) (Vec k 2)).comp (U.subtype.comp N.ker.subtype)
  let W := A.range
  have inj : Function.Injective A := by
    intro u v eq
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext eq (u.property.trans v.property.symm)
  have wd : finrank k W=finrank k N.ker := LinearMap.finrank_range_of_inj inj
  have member (w : Vec k m) : w∈W ↔ (w,(0 : Vec k 2))∈U := by
    constructor
    · rintro ⟨z,rfl⟩
      have id : (A z,(0 : Vec k 2))=z.val.val := Prod.ext rfl z.property.symm
      exact id ▸ z.val.property
    · intro hz
      exact ⟨⟨⟨(w,0),hz⟩,rfl⟩,rfl⟩
  have level (t : Vec k 2) (ht : t∈N.range) : ∀ w∈W, quad (P.matrix t) w=0 := by
    obtain ⟨v,rfl⟩ := ht
    exact fun w hw ↦ P.tangent_isotropic van (x:=v.val.1) (t:=v.val.2) v.property ((member w).mp hw)
  have bound (t : Vec k 2) (ht : t∈N.range) := isotropicSpace_radical_dimension (P.matrix t)
    ((P.sym₀.smul _).add (P.sym₁.smul _)) W (level t ht)
  have wdims := N.finrank_range_add_finrank_ker
  have ndims := Submodule.finrank_le N.range
  rw [finrank_fin_fun] at ndims
  have rangeZero : N.range=⊥ := by
    by_contra nz
    obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    have ker := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at ker
    have rk := minimum t nt
    have first := bound t ht
    have meet : finrank k (W ⊓ (P.matrix t).mulVecLin.ker : Submodule k (Vec k m))≤
        finrank k (P.matrix t).mulVecLin.ker := Submodule.finrank_mono inf_le_right
    have dimN : finrank k N.range=2 := by omega
    have sur := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [dimN,finrank_fin_fun]))
    obtain ⟨p,_,atCommon⟩ := regular
    have common : (P.matrix p).mulVecLin.ker=P.commonRadical := by
      ext x
      change P.matrix p *ᵥ x=0 ↔ x∈⨅ u : Vec k 2,(P.matrix u).mulVecLin.ker
      rw [Submodule.mem_iInf]
      exact atCommon x
    have cap := bound p (LinearMap.range_eq_top.mpr sur ▸ Submodule.mem_top)
    rw [common] at cap
    have pos : 1≤finrank k (W ⊓ P.commonRadical : Submodule k (Vec k m)) := by omega
    obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp pos)
    apply output w hw.2 nw
    apply P.tangent_output_zero van _ ((member w).mp hw.1) hw.2
    intro u
    obtain ⟨v,hv⟩ := sur u
    exact ⟨v.val.1,(show (v.val.1,u)=v.val from Prod.ext rfl hv.symm) ▸ v.property⟩
  have inc : U≤(LinearMap.snd k (Vec k m) (Vec k 2)).ker := fun z hz ↦
    (Submodule.mem_bot k).mp (rangeZero ▸ N.mem_range_self ⟨z,hz⟩)
  apply Submodule.eq_of_le_of_finrank_le inc
  have dims := (LinearMap.snd k (Vec k m) (Vec k 2)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr Prod.snd_surjective,finrank_top,Module.finrank_prod,
    finrank_fin_fun,finrank_fin_fun] at dims
  omega

theorem sixActive_regularModRadical (P : Pencil k 6) (active : sixActiveRadical P) :
    P.regularModRadical := by
  obtain ⟨p,np,common,_⟩ := active
  refine ⟨p,np,fun x ↦ ?_⟩
  change x∈(P.matrix p).mulVecLin.ker ↔ _
  rw [common,commonRadical,Submodule.mem_iInf]
  rfl

/-- In the two active common-radical cases, the cubic on its eight
effective coordinates contains exactly one vector six-space. The same
argument rules out every larger contained space. -/
theorem six_activeSpace_unique [CharZero k] {n : ℕ} (P : Pencil k 6) {F : Poly k n}
    (model : P.hasModel F) (eff : effective F=8) (minimum : P.minRank 3) (active : sixActiveRadical P)
    (U : Submodule k (Vec k 6 × Vec k 2)) (large : 6≤finrank k U)
    (van : ∀ z∈U, quad (P.matrix z.2) z.1 + dot (fun i ↦ eval z.2 (P.b i)) z.1 + eval z.2 P.C=0) :
    U=(LinearMap.snd k (Vec k 6) (Vec k 2)).ker :=
  regularModRadical_space_unique (by decide) P minimum (P.sixActive_regularModRadical active)
    (P.commonRadical_output_ne_zero eff model) U large van

end Pencil
end DimensionGrowth
