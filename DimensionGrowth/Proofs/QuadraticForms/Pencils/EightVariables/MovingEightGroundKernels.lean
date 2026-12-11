/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentTransport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput

/-! Nonconstant linear and constant radical witnesses over the original
field, obtained from the tangent pencil in any geometric frame. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth.MovingEightPair
variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem descend_constant {n : ℕ} (A B : Mat k n) (x : Vec E n) (nz : x≠0)
    (ha : A.map (algebraMap k E) *ᵥ x=0) (hb : B.map (algebraMap k E) *ᵥ x=0) :
    ∃ w : Vec k n,w≠0 ∧ A *ᵥ w=0 ∧ B *ᵥ w=0 := by
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! h; exact nz (funext h)
  obtain ⟨f,nf⟩ := Module.Projective.exists_dual_ne_zero k hi
  have kill (M : Mat k n) (hm : M.map (algebraMap k E) *ᵥ x=0) : M *ᵥ (f ∘ x)=0 := by
    funext j
    have eq := (congrArg f (congrFun hm j)).trans f.map_zero
    change f (∑ a,algebraMap k E (M j a)*x a)=0 at eq
    change (∑ a,M j a*f (x a))=0
    simpa only [←Algebra.smul_def,map_sum,map_smul,smul_eq_mul] using eq
  exact ⟨f ∘ x,fun h ↦ nf (congrFun h i),kill A ha,kill B hb⟩

private def generator (E : Type) [Field E] : Vec E 2 →ₗ[E] Vec E 6 where
  toFun t := ![-t 1,t 0,0,0,0,0]
  map_add' s t := by funext i; fin_cases i <;> simp [Pi.add_apply,add_comm]
  map_smul' a s := by funext i; fin_cases i <;> simp

theorem ground_kernel_witnesses [NeZero (2:E)] (P : Pencil k 6) (Q : Pencil E 2) (reg : Q.regular)
    (r : Vec E 2 ≃ₗ[E] Vec E 2) (e d : Vec E 6 ≃ₗ[E] Vec E 6)
    (mat : let ι := algebraMap k E; ∀ t x,d ((t 0 • P.M₀.map ι+t 1 • P.M₁.map ι) *ᵥ x)=
      tangentMatrix (r t) (Q.matrix (r t)) *ᵥ e x) :
    (∃ u v : Vec k 6,(u,v)∈(kernelEquations P.M₀ P.M₁).ker ∧ P.M₀ *ᵥ v≠0) ∧
      ∃ w : Vec k 6,w≠0 ∧ w∈P.commonRadical := by
  let ι := algebraMap k E
  let A := P.M₀.map ι
  let B := P.M₁.map ι
  let K (t : Vec E 2) (x : Vec E 6) := (t 0 • A+t 1 • B) *ᵥ x
  let s := (![1,0] : Vec E 2)
  let q := (![0,1] : Vec E 2)
  let L := e.symm.toLinearMap.comp ((generator E).comp r.toLinearMap)
  have hL : ∀ t,K t (L t)=0 := (linearKernel_in_frame Q reg r e d K mat L).mpr
    ⟨1,0,fun t ↦ by simp [L,generator]⟩
  have sys : (L s,L q)∈(kernelEquations A B).ker := by
    apply (mem_kernelEquations ..).mpr
    intro t
    have eq : t=t 0 • s+t 1 • q := by funext i; fin_cases i <;> simp [s,q]
    have value : L t=t 0 • L s+t 1 • L q := (congrArg L eq).trans (by rw [map_add,map_smul,map_smul])
    exact value ▸ hL t
  change ((A *ᵥ L s,B *ᵥ L q),A *ᵥ L q+B *ᵥ L s)=0 at sys
  have fixed := commonKernel_in_frame Q reg r e d K mat
  have cross : A *ᵥ L q≠0 := by
    intro hz
    have a : A *ᵥ L s=0 := congrArg (fun v ↦ v.1.1) sys
    have b : B *ᵥ L s=0 := by simpa only [hz,zero_add] using (show A *ᵥ L q+B *ᵥ L s=0 from congrArg Prod.snd sys)
    obtain ⟨v,hv⟩ := (fixed (L s)).mp (fun t ↦ by simp [K,add_mulVec,smul_mulVec,a,b])
    have coords : generator E (r s)=![0,0,v,0,0,0] := by simpa [L] using hv
    have zero : r s=0 := by
      funext i; fin_cases i
      · exact congrFun coords 1
      · simpa [generator] using congrFun coords 0
    have nor := r.injective (zero.trans r.map_zero.symm)
    simpa [s] using congrFun nor 0
  refine ⟨kernelSection_descends P.M₀ P.M₁ (L s) (L q) sys cross,?_⟩
  let w := e.symm (![0,0,1,0,0,0] : Vec E 6)
  have nz : w≠0 := by
    intro hz
    have eq := (e.apply_symm_apply (![0,0,1,0,0,0] : Vec E 6)).symm.trans ((congrArg e hz).trans e.map_zero)
    simpa using congrFun eq 2
  have every := (fixed w).mpr ⟨1,e.apply_symm_apply _⟩
  obtain ⟨y,ny,ha,hb⟩ := descend_constant P.M₀ P.M₁ w nz (by simpa [K,s] using every s) (by simpa [K,q] using every q)
  refine ⟨y,ny,?_⟩
  simp only [Pencil.commonRadical,Submodule.mem_iInf]
  exact fun t ↦ (show P.matrix t *ᵥ y=0 by simp [Pencil.matrix,add_mulVec,smul_mulVec,ha,hb])

end DimensionGrowth.MovingEightPair
