/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourThinLevels
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricTwoRadicalRows
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The existence of any zero-level scalar forces a nonzero cubic minor
on the original displacement and frequency grid. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour

variable {k : Type} [Field k]

def free (M : Mat k 6) (B : Fin 6 → Poly k 3) (v : Vec k 6) (p : Vec k 3) :=
  ∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0

def aligned (M : Mat k 6) (B : Fin 6 → Poly k 3) (v : Vec k 6) (p : Vec k 3) :=
  ∃ U : k,∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v+U*eval p (quadricRadicalOutputMap M B c)=0

theorem scalarLocus (M : Mat k 6) (rank : M.rank=4) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B) :
    ∃ S : Set (Vec (Alg k) (9+9)),complexity S 22 ∧ codimAtLeast S 1 ∧
      ∀ z : Vec k (9+9),aligned M B (front (n:=3) (back z)) (back (m:=6) (front z)) → geomGrid S z := by
  let V := M.mulVecLin.ker
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at dim
  have two : finrank k V=2 := by change finrank k M.mulVecLin.ker=_;omega
  have neV : V≠⊥ := by intro zero;rw [zero,finrank_bot] at two;omega
  obtain ⟨c,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot neV
  let a : M.mulVecLin.ker := ⟨c,hc⟩
  let Q := quadricRadicalOutputMap M B
  obtain ⟨t,nt⟩ : ∃ t : Vec k 3,eval t (Q a)≠0 := by
    by_contra! zero
    exact nc (ess c hc (fun t ↦ (quadricRadicalOutput_eval M B a t).symm.trans (zero t)))
  let ev := (aeval t).toLinearMap.comp Q
  have nev : ev≠0 := fun eq ↦ nt (DFunLike.congr_fun eq a)
  have ed := Module.Dual.finrank_ker_add_one_of_ne_zero nev
  have nk : ev.ker≠⊥ := by intro zero;rw [zero,finrank_bot] at ed;change 0+1=finrank k V at ed;omega
  obtain ⟨b,hb,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
  obtain ⟨j,nj⟩ := Function.ne_iff.mp (show b.val≠0 from fun h ↦ nb (Subtype.ext h))
  change b.val j≠0 at nj
  let v₀ : Vec k 6 := Pi.single j 1
  have bv : b.val ⬝ᵥ v₀≠0 := by simpa only [v₀,dotProduct_single_one] using nj
  have bt : eval t (Q b)=0 := hb
  let f : Vec k 18 →ₗ[k] Vec k 3 := LinearMap.funLeft k k (fun i : Fin 3 ↦ (i.natAdd 6).castAdd 9)
  let g : Vec k 18 →ₗ[k] Vec k 6 := LinearMap.funLeft k k (fun i : Fin 6 ↦ (i.castAdd 3).natAdd 9)
  let L (u : V) := functionalPolynomial ((dotProductEquiv k (Fin 6) u.val).comp g)
  let R (u : V) := linearPullback f (Q u)
  let D := L b*R a-L a*R b
  have val (z : Vec k 18) : eval z D=b.val ⬝ᵥ g z*eval (f z) (Q a)-a.val ⬝ᵥ g z*eval (f z) (Q b) := by
    simp [D,L,R,eval_functionalPolynomial,eval_linearPullback,dotProductEquiv,dotProduct]
  let z₀ := Fin.append (Fin.append (0 : Vec k 6) t) (Fin.append v₀ (0 : Vec k 3))
  have ft : f z₀=t := by funext i;change Fin.append _ _ _=_;rw [Fin.append_left,Fin.append_right]
  have gv : g z₀=v₀ := by funext i;change Fin.append _ _ _=_;rw [Fin.append_right,Fin.append_left]
  have nz : D≠0 := by
    intro eq
    have at₀ := val z₀
    rw [eq,map_zero,ft,gv,bt,mul_zero,sub_zero] at at₀
    exact mul_ne_zero bv nt at₀.symm
  let P := geometric D
  have nP : P≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap k (Alg k)).injective)).mpr nz
  have lin (u : V) : (L u).IsHomogeneous 1 := functionalPolynomial_hom _
  have quad (u : V) : (R u).IsHomogeneous 2 := homogeneous_linearPullback f (quadricRadicalOutput_homogeneous M B bh _ ⟨u,rfl⟩)
  have hd : P.IsHomogeneous 3 := (((lin b).mul (quad a)).sub ((lin a).mul (quad b))).map _
  let U : Chart (Alg k) 18 := ⟨[P],[]⟩
  have space : U.carrier={z | eval z P=0} := by ext;simp [U,Chart.carrier]
  refine ⟨U.carrier,Chart.complexity_carrier (b:=3) (by simp [U,Chart.bounded,hd.totalDegree_le]),
    Or.inr ⟨by decide,space ▸ affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=17) nP)⟩,?_⟩
  rintro z ⟨u,live⟩
  rw [geomGrid,space,Set.mem_ofPred_eq,show eval (extendVec (algebraMap k (Alg k)) z) P=(algebraMap k (Alg k)) (eval z D) from (map_eval _ _ _).symm]
  apply (map_eq_zero_iff _ (algebraMap k (Alg k)).injective).mpr
  rw [val]
  have a₀ := live a
  have b₀ := live b
  change a.val ⬝ᵥ g z+u*eval (f z) (Q a)=0 at a₀
  change b.val ⬝ᵥ g z+u*eval (f z) (Q b)=0 at b₀
  linear_combination eval (f z) (Q a)*b₀-eval (f z) (Q b)*a₀

end DimensionGrowth.NineRankFour
