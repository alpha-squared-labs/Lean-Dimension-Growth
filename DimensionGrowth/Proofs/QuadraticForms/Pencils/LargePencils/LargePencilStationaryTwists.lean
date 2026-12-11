/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.SignedPolynomialFamilyTwists
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! The regular normal plane with explicit inverses of the total scalar
and the determinant. Its graph has one point over each retained normal
coordinate, including after geometric specialization. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {p : ℕ}

/-- The extra two source coordinates store the inverse of the total scalar
and the inverse determinant. The polynomial mask tests both shifted endpoints. -/
def normalInverseTwists (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4)) : Twists k p 4 2 where
  domain z := {x | eval z (geometric L)*x 2=1 ∧ eval (front (m:=2) (n:=2) x) (geometric D)*x 3=1 ∧
    eval (Fin.append z x) (geometric M)≠0}
  phase := V
  outputs i := X ((i.castAdd 2).natAdd p)
  unit := rename (fun i : Fin 2 ↦ (i.castAdd 2).natAdd p) D

private theorem inverseOutput (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4))
    (z : Vec (Alg k) p) (x : Vec (Alg k) 4) : (normalInverseTwists L D M V).D z x=front (m:=2) (n:=2) x := by
  funext i
  simp only [Twists.D,normalInverseTwists,geometric,map_X,eval_X,Fin.append_right,front]

private theorem inverseTail_unique {K : Type} [Field K] {l d : K} {u v : Vec K 2}
    (a : l*u 0=1) (b : d*u 1=1) (c : l*v 0=1) (e : d*v 1=1) : u=v := by
  have nl : l≠0 := fun h ↦ by simp [h] at a
  have nd : d≠0 := fun h ↦ by simp [h] at b
  funext i; fin_cases i
  · exact mul_left_cancel₀ nl (a.trans c.symm)
  · exact mul_left_cancel₀ nd (b.trans e.symm)

theorem normalInverseTwists_finite (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4)) :
    (normalInverseTwists L D M V).finiteFibres := by
  intro z w
  apply Set.Subsingleton.finite
  rintro x ⟨⟨sx,dx,_⟩,hx⟩ y ⟨⟨sy,dy,_⟩,hy⟩
  have eq := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  rw [inverseOutput,inverseOutput] at eq
  rw [←eq] at dy
  have tail : back (m:=2) (n:=2) x=back (m:=2) (n:=2) y := inverseTail_unique sx dx sy dy
  exact Fin.append_castAdd_natAdd.symm.trans ((congrArg₂ Fin.append eq tail).trans Fin.append_castAdd_natAdd)

private theorem normalInverseTwists_domain (p d : ℕ) : ∃ B, ∀ (k : Type) [Field k]
    (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4)), L.totalDegree≤d → D.totalDegree≤d → M.totalDegree≤d →
    complexity (joint (normalInverseTwists L D M V).domain) B := by
  let B := (p+4)+(d+4)+1
  refine ⟨B,?_⟩
  intro k _ L D M V ld dd md
  let head : Fin p → Fin (p+4) := Fin.castAdd 4
  let norm (i : Fin 2) := (i.castAdd 2).natAdd p
  let l := rename head (geometric L)
  let e := rename norm (geometric D)
  let C : Chart (Alg k) (p+4) := ⟨[l*X ((2:Fin 4).natAdd p)-1,e*X ((3:Fin 4).natAdd p)-1],[geometric M]⟩
  have geo {r} (P : Poly k r) : (geometric P).totalDegree=P.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have line (Q : Poly (Alg k) (p+4)) (i : Fin (p+4)) (le : Q.totalDegree≤d) : (Q*X i-1).totalDegree≤d+4 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp;omega)) (by simp))
  have sz : C.bounded (d+4) := by
    have dl : l.totalDegree≤d := (totalDegree_rename_le ..).trans ((geo L).le.trans ld)
    have de : e.totalDegree≤d := (totalDegree_rename_le ..).trans ((geo D).le.trans dd)
    simp [C,Chart.bounded,line _ _ dl,line _ _ de,geo,md.trans (by omega : d≤d+4)]
  have eq : joint (normalInverseTwists L D M V).domain=C.carrier := by
    ext y
    simp [joint,normalInverseTwists,C,Chart.carrier,eval_rename,l,e,sub_eq_zero,head,norm,
      Function.comp_def,and_assoc,-Fin.natAdd_eq_addNat,Fin.append_castAdd_natAdd]
    intro _ _; rfl
  rw [eq]
  exact Chart.complexity_carrier sz

/-- All polynomial data have a common complexity budget in the base
variables, the two genuine frequencies and both inverse coordinates. -/
theorem normalInverseTwists_size (p d : ℕ) : ∃ B, ∀ (k : Type) [Field k] (L : Poly k p)
    (D : Poly k 2) (M V : Poly k (p+4)), L.totalDegree≤d → D.totalDegree≤d → M.totalDegree≤d → V.totalDegree≤d →
    (normalInverseTwists L D M V).size B := by
  obtain ⟨b,mask⟩ := normalInverseTwists_domain p d
  obtain ⟨B,size⟩ := signedPolynomialTwists_size p 4 2 b (d+1)
  refine ⟨B,?_⟩
  intro k _ L D M V ld dd md vd
  apply size k _ ((totalDegree_rename_le ..).trans (dd.trans (by omega))) (mask k L D M V ld dd md) (vd.trans (by omega))
  · intro i; exact (totalDegree_X _).le.trans (by omega)
  · intro σ z x
    have exti (i) : extendVec σ.toRingHom x i=σ (x i) := rfl
    simp only [normalInverseTwists,Set.mem_ofPred_eq,←mapAppend,
      show front (m:=2) (n:=2) (extendVec σ.toRingHom x)=extendVec σ.toRingHom (front (m:=2) (n:=2) x) from rfl,
      eval_geometric_conjugate,exti,←map_mul,map_eq_one_iff _ σ.injective,map_ne_zero_iff _ σ.injective]
  · rintro z x ⟨_,h,_⟩
    have nz : eval (front (m:=2) (n:=2) x) (geometric D)≠0 := fun s ↦ by simp [s] at h
    simp only [normalInverseTwists,geometric,MvPolynomial.map_rename,eval_rename,Function.comp_def,Fin.append_right]
    exact nz

theorem normalInverseTwists_dim (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4))
    (z : Vec (Alg k) p) : dimAtMost ((normalInverseTwists L D M V).domain z) 2 := by
  let T := normalInverseTwists L D M V
  obtain ⟨b,mask⟩ := normalInverseTwists_domain p (max (max L.totalDegree D.totalDegree) M.totalDegree)
  have sz := mask k L D M V ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..)) (le_max_right ..)
  have fibre : T.domain z={x | Fin.append z x∈joint T.domain} := by ext x; simp [joint]
  apply incidence_dimension_over_head (m:=2) (n:=2) (a:=2) (d:=0) (T.domain z) (fibre ▸ sz.fibre z) Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ 2).le) (fun _ _ ↦ Set.mem_univ _)
  intro t
  apply dimAtMost_zero_of_finite
  apply Set.Subsingleton.finite
  rintro u ⟨lu,du,_⟩ v ⟨lv,dv,_⟩
  have hf (w : Vec (Alg k) 2) : front (m:=2) (n:=2) (Fin.append t w)=t := funext (Fin.append_left t w)
  rw [hf] at du dv
  exact inverseTail_unique lu du lv dv

end DimensionGrowth.Pencil
