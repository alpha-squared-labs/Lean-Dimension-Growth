/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroPolynomials
import TauCeti.Algebra.MvPolynomial.Degrees
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Uniform degree and constructible-complexity bounds for the actual
inverse-centre twist family over the residue field. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneBaseNonzero
variable {k : Type} [Field k] {m d : ℕ}

theorem degrees (G : Mat k d) (P : Poly k (m+1)) (hom : P.IsHomogeneous 3) :
    let V := polynomials G P
    (∀ i,(V.equation i).totalDegree≤3) ∧ V.inverse.totalDegree≤3 ∧ V.openMask.totalDegree≤5 ∧
      V.phase.totalDegree≤7 ∧ (∀ i,(V.outputs i).totalDegree≤3) := by
  intro V
  let N := Base m d+Fibre m
  let z := front (m:=Base m d) (n:=Fibre m) (X : Vec (Poly k N) N)
  let u := back (m:=Base m d) (n:=Fibre m) (X : Vec (Poly k N) N)
  let p : Vec (Poly k N) (m+1) := front (n:=m+1) (front (n:=d+d) z)
  let v : Vec (Poly k N) (m+1) := back (m:=m+1) (front (n:=d+d) z)
  let h : Vec (Poly k N) d := front (n:=d) (back (m:=(m+1)+(m+1)) z)
  let l : Vec (Poly k N) d := back (m:=d) (back (m:=(m+1)+(m+1)) z)
  let x : Vec (Poly k N) (m+1) := front (n:=2) (front (m:=(m+1)+2) (n:=1) u)
  let sr : Vec (Poly k N) 2 := back (m:=m+1) (front (m:=(m+1)+2) (n:=1) u)
  let j := back (m:=(m+1)+2) u 0
  let gh (i : Fin d) := ∑ a,C (G i a)*h a
  let f (i : Fin d) := C (2:k)⁻¹*(l i+sr 1*(x+p) 0*gh i)
  have add {A B : Poly k N} {a : ℕ} (bd : A.totalDegree≤a) (cd : B.totalDegree≤a) :
      (A+B).totalDegree≤a := (totalDegree_add ..).trans (max_le bd cd)
  have mul {A B : Poly k N} {a b : ℕ} (bd : A.totalDegree≤a) (cd : B.totalDegree≤b) :
      (A*B).totalDegree≤a+b := (totalDegree_mul ..).trans (Nat.add_le_add bd cd)
  have dx (i) : (x i).totalDegree≤1 := (totalDegree_X ..).le
  have ds (i) : (sr i).totalDegree≤1 := (totalDegree_X ..).le
  have dh (i) : (h i).totalDegree≤1 := (totalDegree_X ..).le
  have dl (i) : (l i).totalDegree≤1 := (totalDegree_X ..).le
  have dv (i) : (v i).totalDegree≤1 := (totalDegree_X ..).le
  have plus (i) : ((x+p) i).totalDegree≤1 := add (dx i) (show (p i).totalDegree≤1 from (totalDegree_X ..).le)
  have lin {a : ℕ} (g : Fin d → k) (f : Fin d → Poly k N) (fd : ∀ i,(f i).totalDegree≤a) :
      (∑ i,C (g i)*f i).totalDegree≤a := totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_mul ..).trans (by simpa using fd i)
  have dg (i) : (gh i).totalDegree≤1 := lin _ _ dh
  have df (i) : (f i).totalDegree≤3 := (totalDegree_mul ..).trans (by
    rw [totalDegree_C,zero_add];exact add ((dl i).trans (by decide)) (mul (mul (ds 1) (plus 0)) (dg i)))
  have co : (sr 0*x 0+sr 1*(x+p) 0).totalDegree≤2 := add (mul (ds 0) (dx 0)) (mul (ds 1) (plus 0))
  have dj : j.totalDegree≤1 := (totalDegree_X ..).le
  have ev (s : Vec (Poly k N) (m+1)) (bd : ∀ i,(s i).totalDegree≤1) : (eval₂Hom C s P).totalDegree≤3 :=
    (totalDegree_aeval_le (D:=1) P (fun i _ ↦ bd i)).trans ((Nat.mul_one _).le.trans hom.totalDegree_le)
  have q : (∑ i,h i*gh i).totalDegree≤2 := totalDegree_finsetSum_le fun i _ ↦ mul (dh i) (dg i)
  have corr : (∑ i,f i*(∑ a,C (G⁻¹ i a)*f a)).totalDegree≤6 :=
    totalDegree_finsetSum_le fun i _ ↦ mul (df i) (lin _ _ df)
  have two : (2:Poly k N).totalDegree≤0 := by simpa only [map_ofNat] using (totalDegree_C (σ:=Fin N) (2:k)).le
  refine ⟨fun i ↦ add (add (mul (ds 0) (mul (dx 0) (dx i))) (mul (ds 1) (mul (plus 0) (plus i)))) ((dv i).trans (by decide)),
    (totalDegree_sub ..).trans (max_le (mul dj co) (by simp)),
    mul (mul (mul (mul (ds 0) (ds 1)) (add (ds 0) (ds 1))) (dx 0)) (plus 0),?_,fun i ↦ ?_⟩
  · apply (totalDegree_sub ..).trans (max_le ?_ (mul (mul two dj) corr))
    apply (show _≤4 from add (add (mul (ds 0) (ev x dx)) (mul (ds 1) (ev _ plus))) ?_).trans (by decide)
    exact mul (mul (mul (ds 1) (plus 0)) (totalDegree_C _).le) q
  · cases i using Fin.addCases (m:=m+1) (n:=m+1) with
    | left i =>
      change (Fin.append (fun i ↦ sr 1*((x+p) 0*(x+p) i)) x (i.castAdd (m+1))).totalDegree≤3
      rw [Fin.append_left];exact mul (ds 1) (mul (plus 0) (plus i))
    | right i =>
      change (Fin.append (fun i ↦ sr 1*((x+p) 0*(x+p) i)) x (i.natAdd (m+1))).totalDegree≤3
      rw [Fin.append_right];exact (dx i).trans (by decide)

set_option maxHeartbeats 550000 in
theorem bounded (m d : ℕ) : ∃ B, ∀ (k : Type) [Field k] (G : Mat k d) (P : Poly k (m+1)),
    P.IsHomogeneous 3 → (twists G P).size B := by
  let N := Base m d+Fibre m
  let a := max (m+3) 7
  obtain ⟨B,applySize⟩ := polynomialTwists_size (Base m d) (Fibre m) ((m+1)+(m+1)) (N+a+1) 7
  refine ⟨B,?_⟩
  intro k _ G P hom
  let T := twists G P
  let V := polynomials G P
  let D : Chart (Alg k) N := ⟨geometric V.inverse::List.ofFn (fun i ↦ geometric (V.equation i)),[geometric V.openMask]⟩
  have deg := degrees G P hom
  have cmp (Q : Poly k N) : (geometric Q).totalDegree≤Q.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective,le_refl]
  have graph : joint T.domain=D.carrier := by
    ext w
    let z : Vec (Alg k) (Base m d) := front w
    let u : Vec (Alg k) (Fibre m) := back w
    have split : Fin.append z u=w := Fin.append_castAdd_natAdd
    let η := algebraMap k (Alg k)
    have read := polynomials_eval η G P z u
    rw [split] at read
    have eq (Q : Poly k N) : eval w (geometric Q)=eval₂Hom η w Q := by rw [geometric,eval_map];rfl
    have eqs (i) : eval₂Hom η w (V.equation i)=(values η G P z u).equation i := congrFun (congrArg Values.equation read) i
    have inv : eval₂Hom η w V.inverse=(values η G P z u).inverse := congrArg Values.inverse read
    have nz : eval₂Hom η w V.openMask=(values η G P z u).openMask := congrArg Values.openMask read
    change ((values η G P z u).equation=0 ∧ (values η G P z u).inverse=0 ∧ (values η G P z u).openMask≠0) ↔ _
    change _ ↔ (∀ Q∈D.equations,eval w Q=0) ∧ ∀ Q∈D.inequations,eval w Q≠0
    simp only [D,List.forall_mem_cons,List.forall_mem_ofFn_iff,List.not_mem_nil,
      false_implies,implies_true,and_true,eq,inv,nz,eqs]
    simp only [funext_iff,Pi.zero_apply]
    exact ⟨fun h ↦ ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h ↦ ⟨h.1.2,h.1.1,h.2⟩⟩
  have cv : D.bounded a := by
    refine ⟨by simp [D,a],?_⟩
    intro Q mem
    simp only [D,List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at mem
    rcases mem with (rfl|⟨i,rfl⟩)|rfl
    · exact (cmp _).trans (deg.2.1.trans (by dsimp [a];omega))
    · exact (cmp _).trans ((deg.1 i).trans (by dsimp [a];omega))
    · exact (cmp _).trans (deg.2.2.1.trans (by dsimp [a];omega))
  apply applySize k T rfl (graph ▸ Chart.complexity_carrier cv) deg.2.2.2.1 (fun i ↦ (deg.2.2.2.2 i).trans (by decide))
  intro σ z u
  let η := algebraMap k (Alg k)
  have ev := values_map η σ.toRingHom G P z u
  have fixed : σ.toRingHom.comp η=η := RingHom.ext σ.commutes
  rw [fixed] at ev
  let ok (V : Values (Alg k) m) := V.equation=0 ∧ V.inverse=0 ∧ V.openMask≠0
  change ok (values η G P (σ.toRingHom ∘ z) (σ.toRingHom ∘ u)) ↔ ok (values η G P z u)
  rw [←ev]
  simp only [ok,Values.map,funext_iff,Function.comp_apply,Pi.zero_apply,map_eq_zero,map_ne_zero]


end DimensionGrowth.PlaneBaseNonzero
