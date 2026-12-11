/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineFrequency
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The full-amplitude incidence in the original shift and frequency.
A scalar variable is projected out only after all N+2 equations and
the nonzero leading normal displacement have been imposed. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricZeroLineTopSet (S : Set (Vec k (N+3))) (g : Vec k 2)
    (D : Fin N → Poly k (N+3)) (A B : Poly k (N+3)) : Set (Vec k ((N+3)+(N+3))) :=
  {x | let h : Vec k (N+3) := front x
       let w : Vec k (N+3) := back x
       h∈S ∧ (back (m:=N) h) 0 ≠ 0 ∧ ∃ u : k,
         quadricZeroLineFrequency g h w=u • ((fun i ↦ eval h (D i)),eval h A,eval h B)}

theorem quadricZeroLine_topSet_complexity (N b : ℕ) :
    ∃ L, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k (N+3))) (g : Vec k 2)
      (D : Fin N → Poly k (N+3)) (A B : Poly k (N+3)), complexity S b →
      (∀ i, (D i).totalDegree ≤ 3) → A.totalDegree ≤ 3 → B.totalDegree ≤ 3 →
        complexity (quadricZeroLineTopSet S g D A B) L := by
  classical
  let n := N+3
  let m := n+n
  let c := (m+1)+(N+4)+1
  obtain ⟨a,project⟩ := nonemptyFibre_complexity m 1 c
  refine ⟨(m+b)+a+(m+b)*a,?_⟩
  intro k _ _ S g D A B cS degD degA degB
  let I (i : Fin n) : Fin (m+1) := (i.castAdd n).castAdd 1
  let J (i : Fin n) : Fin (m+1) := (i.natAdd n).castAdd 1
  let U : Poly k (m+1) := X ((0:Fin 1).natAdd m)
  let Q := quadricZeroLineDirection N g
  let L (i : Fin N) : Poly k (m+1) := X (J (i.castAdd 3))-U*rename I (D i)
  let aP : Poly k (m+1) := (∑ i : Fin n, C (Q i)*X (J i))-U*rename I A
  let bP : Poly k (m+1) := (∑ i : Fin n, X (J i)*X (I i))-U*rename I B
  let Y : Poly k (m+1) := X (I ((0:Fin 3).natAdd N))
  let C₀ : Chart k (m+1) := ⟨(List.ofFn L)++[aP,bP],[Y]⟩
  have ud : U.totalDegree=1 := totalDegree_X _
  have muldeg (P : Poly k n) (hp : P.totalDegree ≤ 3) : (U*rename I P).totalDegree ≤ 4 := by
    have d := (totalDegree_rename_le I P).trans hp
    exact (totalDegree_mul ..).trans (by rw [ud]; omega)
  have dl (i) : (L i).totalDegree ≤ 4 :=
    (totalDegree_sub ..).trans (max_le (by simp) (muldeg _ (degD i)))
  have da : aP.totalDegree ≤ 4 :=
    (totalDegree_sub ..).trans (max_le (totalDegree_finsetSum_le (fun i _ ↦
      (totalDegree_mul ..).trans (by simp))) (muldeg _ degA))
  have db : bP.totalDegree ≤ 4 :=
    (totalDegree_sub ..).trans (max_le (totalDegree_finsetSum_le (fun i _ ↦
      (totalDegree_mul ..).trans (by simp))) (muldeg _ degB))
  have bd : C₀.bounded (N+4) := by
    refine ⟨by simp [C₀],?_⟩
    intro P mem
    have cases : (∃ i, L i=P) ∨ P=aP ∨ P=bP ∨ P=Y := by simpa [C₀,eq_comm] using mem
    rcases cases with ⟨i,rfl⟩ | rfl | rfl | rfl
    · exact (dl i).trans (by omega)
    · exact da.trans (by omega)
    · exact db.trans (by omega)
    · simp [Y]
  let Pset := {x : Vec k m | ∃ z : Vec k 1, Fin.append x z∈C₀.carrier}
  have cp : complexity Pset a := project k _ (Chart.complexity_carrier bd)
  let fst : Vec k m →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj (i.castAdd n))
  have frontC : complexity {x | fst x∈S} (m+b) := complexity_linearPullback fst cS
  have top (x : Vec k m) (z : Vec k 1) :
      Fin.append x z ∈ C₀.carrier ↔ (back (m:=N) (front (m:=n) x)) 0 ≠ 0 ∧
        quadricZeroLineFrequency g (front x) (back x) =
          z 0 • ((fun i ↦ eval (front x) (D i)),eval (front x) A,eval (front x) B) := by
    let h : Vec k n := front x
    let w : Vec k n := back x
    let xz := Fin.append x z
    have first : xz ∘ I=h := funext fun i ↦ Fin.append_left .. 
    have last (i : Fin n) : xz (J i)=w i := Fin.append_left ..
    have hI (i : Fin n) : xz (I i)=h i := congrFun first i
    have u : eval xz U=z 0 := by rw [show U = _ from rfl,eval_X]; exact Fin.append_right ..
    have tests (i) : eval xz (L i)=0 ↔ (front (n:=3) w) i=z 0*eval h (D i) := by
      simp only [L,map_sub,map_mul,eval_X,last,u,eval_rename,first,sub_eq_zero]; rfl
    have tA : eval xz aP=0 ↔ dot w Q=z 0*eval h A := by
      simp only [aP,map_sub,map_sum,map_mul,eval_C,eval_X,last,u,eval_rename,first,sub_eq_zero]
      simp [dot,mul_comm]
    have tB : eval xz bP=0 ↔ dot w h=z 0*eval h B := by
      simp only [bP,map_sub,map_sum,map_mul,eval_X,last,hI,u,eval_rename,first,sub_eq_zero]; rfl
    have y : eval xz Y=(back (m:=N) h) 0 := by rw [show Y = _ from rfl,eval_X]; exact hI _
    change ((∀ P ∈ C₀.equations, eval xz P=0) ∧ (∀ P ∈ C₀.inequations, eval xz P≠0)) ↔ _
    simp only [C₀,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq,y,or_imp,forall_and]
    constructor
    · rintro ⟨⟨all,ab⟩,hp⟩
      exact ⟨hp,Prod.ext (funext fun i ↦ (tests i).mp (all _ ⟨i,rfl⟩))
        (Prod.ext (tA.mp ab.1) (tB.mp ab.2))⟩
    · rintro ⟨hp,e⟩
      refine ⟨⟨fun P m ↦ ?_,tA.mpr (congrArg (fun z ↦ z.2.1) e),tB.mpr (congrArg (fun z ↦ z.2.2) e)⟩,hp⟩
      obtain ⟨i,rfl⟩ := m
      exact (tests i).mpr (congrFun (congrArg Prod.fst e) i)
  convert frontC.inter cp using 1
  ext x
  change (_ ∧ _ ∧ ∃ u : k, _) ↔ _ ∧ ∃ z : Vec k 1, Fin.append x z ∈ C₀.carrier
  constructor
  · rintro ⟨h,hp,u,eq⟩
    exact ⟨h,fun _ ↦ u,(top x _).mpr ⟨hp,eq⟩⟩
  · rintro ⟨h,z,hz⟩
    obtain ⟨hp,eq⟩ := (top x z).mp hz
    exact ⟨h,hp,z 0,eq⟩

end DimensionGrowth
