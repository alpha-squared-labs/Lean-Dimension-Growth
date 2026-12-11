/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleScalar
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencySupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! The unique translated scalar is projected directly to the original
variables. The support loses one tangent-frequency equation. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

/-- Two rows express a bounded contribution on one constructible locus
and the zero contribution on its complement. -/
theorem supportedFifthRows (N b j : ℕ) (wide : 7≤N) (β C : ℝ) (nn : 0≤C)
    (cost : 6*β-j≤5*(N:ℝ)-6) (cap : j≤(N+2)+(N+2))
    (S : Set (Vec (Alg k) ((N+2)+(N+2)))) (cx : complexity S b) (cod : codimAtLeast S j)
    (G : Vec k ((N+2)+(N+2)) → ℂ) (bound : ∀ z,‖G z‖≤C*residueSize k^β)
    (support : ∀ z,G z≠0 → geomGrid S z) :
    let n := N+2
    fitsFifth G C (n+n+Fintype.card Bool*(n+n+max (n+n+1) b)+Fintype.card Bool) := by
  intro n
  let W (u : Bool) : Set (Vec (Alg k) (n+n)) := if u then S else Set.univ
  let row (u : Bool) : ℝ × ℕ := if u then (β,j) else (0,0)
  apply fitsFifth_of_finiteSupports (b:=max (n+n+1) b) row W
  · intro u;cases u <;> simp [row,n] <;> linarith [show (7:ℝ)≤N by exact_mod_cast wide]
  · intro u;cases u <;> simp [row,cap,n]
  · intro u;cases u
    · let U : Chart (Alg k) (n+n) := ⟨[],[]⟩
      have whole : complexity (Set.univ : Set (Vec (Alg k) (n+n))) (n+n+1) :=
        ⟨by omega,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩
      exact whole.enlarge (le_max_left ..)
    · exact cx.enlarge (le_max_right ..)
  · intro u;cases u
    · exact Or.inr ⟨Nat.zero_le _,by simp [W,row,affineDim_univ]⟩
    · exact cod
  · intro z
    by_cases zero : G z=0
    · exact ⟨false,Set.mem_univ _,by simpa [zero,row] using nn⟩
    · exact ⟨true,support z zero,bound z⟩

/-- Covers the single-scalar curve for every active generic radical in
all moving ranks, including a full permitted frequency space. -/
theorem singleCurve_activeRows (N r : ℕ) (wide : 7≤N) (four : 4≤r) :
    ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (mask : Vec k 2 → Prop) (M : EndpointOpen k),
      (∀ t,M.test t → (P.matrix t).rank=r) → (∀ t,M.test t → eta P t≠0) →
      finrank k (curveFrequencySpace P M.test)+N≤2*(r+1) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
        fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (singleCurveTerm P F ψ mask M z)) 4 d := by
  have per (i : Fin N) := rayFrequencySupport N i (by omega)
  choose b chart using per
  let n := N+2
  let B := univ.sup b
  refine ⟨n+n+Fintype.card Bool*(n+n+max (n+n+1) B)+Fintype.card Bool,?_⟩
  intro k _ _ _ _ P F hom model mask M rank active dim ψ nt odd
  let W := curveFrequencySpace P M.test
  let d := finrank k W
  let T := singleCurveTerm P F ψ mask M
  let G (z : Vec k (n+n)) := if front (n:=n) z=0 then 0 else scalarPlaneAverage (T z)
  let β := (N:ℝ)-r/2
  have bound (z) : ‖G z‖≤4*residueSize k^β := by
    by_cases zero : front (n:=n) z=0
    · rw [show G z=0 from ite_eq_left zero,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [show G z=_ from ite_eq_right zero]
      exact singleCurve_activeBound ψ nt odd hom P model mask M rank active z
  have hit (z) (alive : G z≠0) : ∃ a : Vec k 2,T z a≠0 := by
    by_contra! all
    exact alive (by simp [G,scalarPlaneAverage,all])
  by_cases fits : d+1≤N
  · let i : Fin N := ⟨d,by omega⟩
    obtain ⟨U,cx,cod,land⟩ := chart i k F hom W rfl
    have j : (2*N)-(2*r+3)≤N-(d+1) := by change d+N≤2*(r+1) at dim;omega
    have cost : 6*β-(N-(d+1):ℕ)≤5*(N:ℝ)-6 := by
      have span : 2*N≤(N-(d+1))+(2*r+3) := by omega
      have jr : 2*(N:ℝ)≤(N-(d+1):ℕ)+(2*(r:ℝ)+3) := by exact_mod_cast span
      have rr : (4:ℝ)≤r := by exact_mod_cast four
      dsimp [β];linarith [show (7:ℝ)≤N by exact_mod_cast wide]
    apply supportedFifthRows N B (N-(d+1)) wide β 4 (by norm_num) cost (by omega) U
      (cx.enlarge (le_sup (f:=b) (mem_univ i))) cod G bound
    intro z live
    obtain ⟨a,ha⟩ := hit z live
    have mem := (singleCurveTerm_live P F ψ mask M z a ha).2.2
    simpa only [show Fin.append (front (n:=n) z) (back (m:=n) z)=z from Fin.append_castAdd_natAdd] using land (front z) (back z) (pairScale a) mem
  · have le : d≤N := by simpa [d] using W.finrank_le
    have wh : W=⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun];change d=N;omega)
    have all (z) : G z=0 := by
      by_contra live
      obtain ⟨a,ha⟩ := hit z live
      exact (singleCurveTerm_live P F ψ mask M z a ha).2.1 (show _∈W by rw [wh];exact Submodule.mem_top)
    let U : Chart (Alg k) (n+n) := ⟨[],[]⟩
    have cx : complexity (Set.univ : Set (Vec (Alg k) (n+n))) (n+n+1) :=
      ⟨by omega,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩
    have est := supportedFifthRows N (n+n+1) 0 wide 0 4 (by norm_num) (by
      have rr : (7:ℝ)≤N := by exact_mod_cast wide
      push_cast;linarith) (by omega) _ cx (Or.inr ⟨Nat.zero_le _,by simp [affineDim_univ]⟩) G
      (fun z ↦ by simp [all]) (fun z _ ↦ Set.mem_univ _)
    apply est.enlarge
    change n+n+Fintype.card Bool*(n+n+max (n+n+1) (n+n+1))+Fintype.card Bool≤_
    rw [max_self]
    gcongr
    exact le_max_left ..

end DimensionGrowth.MovingRadical
