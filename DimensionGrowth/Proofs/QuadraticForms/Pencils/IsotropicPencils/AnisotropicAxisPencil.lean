/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankWitnessDescent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.GroundRankTwoPencilDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor

/-! A maximal ground member of a pencil with an anisotropic marked
quotient has precisely the common radical as its kernel. The field-size
hypothesis transfers the maximum rank to the geometric pencil. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil RegularRadical

theorem pencil_anisotropicAxis_peak {k : Type} [Field k] [Fintype k] {m : ℕ}
    (P : Pencil k m) (size : m≤Fintype.card k)
    (high : ∃ t,(P.M₁.rank)<(P.matrix t).rank)
    (anis : ∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) :
    ∃ s : Vec k 2,s 0≠0 ∧ (P.matrix s).mulVecLin.ker=P.commonRadical ∧
      (P.matrix s).rank+finrank k P.commonRadical=m ∧ ∀ t,(P.matrix t).rank≤(P.matrix s).rank := by
  obtain ⟨s,_,mx⟩ := univ.exists_max_image (fun v : Vec k 2 ↦ (P.matrix v).rank) univ_nonempty
  have upper (t : Vec k 2) := mx t (mem_univ _)
  have off : s 0≠0 := by
    obtain ⟨t,ht⟩ := high
    have big := ht.trans_le (upper t)
    intro z
    rw [Pencil.matrix,z,zero_smul,zero_add] at big
    by_cases z1 : s 1=0
    · simp [z1] at big
    · rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero z1)] at big
      exact lt_irrefl _ big
  let ι := algebraMap k (Alg k)
  let A := P.matrix s
  let A' := A.map ι
  let B' := P.M₁.map ι
  have cap (t : Alg k) : (A'+t • B').rank≤A'.rank := by
    let L := A'+t • B'
    have small : L.rank≤m := L.rank_le_card_width.trans_eq (Fintype.card_fin _)
    have card : (L.rank:Cardinal)≤Cardinal.mk k := by rw [Cardinal.mk_fintype];exact_mod_cast small.trans size
    let u : Vec (Alg k) 2 := ![ι (s 0),ι (s 1)+t]
    have eq : u 0 • P.M₀.map ι+u 1 • P.M₁.map ι=L := by
      ext i j
      change ι (s 0)*ι (P.M₀ i j)+(ι (s 1)+t)*ι (P.M₁ i j)=ι (s 0*P.M₀ i j+s 1*P.M₁ i j)+t*ι (P.M₁ i j)
      rw [map_add,map_mul,map_mul];ring
    obtain ⟨w,big⟩ := P.rankWitness_of_extension L.rank card u (by rw [eq])
    exact big.trans ((upper w).trans_eq (matrixRank_map A ι).symm)
  have ker : A.mulVecLin.ker=P.commonRadical := by
    apply le_antisymm _ (iInf_le (fun t : Vec k 2 ↦ (P.matrix t).mulVecLin.ker) s)
    intro v hv
    have kill : A *ᵥ v=0 := hv
    let v' := extendVec ι v
    have mapped (M : Mat k m) : ι ∘ (M *ᵥ v) = M.map ι *ᵥ v' := funext (ι.map_mulVec M v)
    have kg : A' *ᵥ v'=0 := by rw [←mapped,kill];ext i;exact ι.map_zero
    have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    have val := symmetricPencil_kernelPair A' B' (sym.map ι) cap kg kg
    have q : quad P.M₁ v=0 := by
      apply ι.injective
      change ι (v ⬝ᵥ P.M₁ *ᵥ v)=ι 0
      rwa [ι.map_dotProduct,mapped,ι.map_zero]
    change v∈P.commonRadical
    rw [Pencil.commonRadical,Submodule.mem_iInf]
    intro t
    obtain ⟨a,b,eq⟩ := Pencil.parameterCoordinates s ![0,1] (by simpa using off) t
    change P.matrix t *ᵥ v=0
    rw [eq,P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,show P.matrix ![0,1]=P.M₁ by simp [Pencil.matrix],
      show P.matrix s *ᵥ v=0 from kill,anis v q,smul_zero,smul_zero,zero_add]
  have dims := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,ker,finrank_fin_fun] at dims
  exact ⟨s,off,ker,dims,upper⟩

end DimensionGrowth
