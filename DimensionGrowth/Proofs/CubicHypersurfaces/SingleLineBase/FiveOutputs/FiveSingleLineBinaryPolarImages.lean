/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePencilTrace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilSplitImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitMemberCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent

/-! Actual polar cuts that factor through two original-field linear coordinates.
All rational zeros off their common kernel lie in at most two hyperplanes. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem binaryRadical_cover {k : Type} [Field k] [CharZero k] {n : ℕ}
    {Q : Poly k n} (hom : Q.IsHomogeneous 2) (nz : Q≠0)
    (T : Submodule k (Vec k n)) (dim : finrank k T+2=n)
    (rad : ∀ t∈T,quadricHessian k n Q*ᵥt=0) :
    ∃ W : Set (Submodule k (Vec k n)),CardBound W 2 ∧
      (∀ H∈W,finrank k H+1=n ∧ T≤H ∧ ∀ x∈H,eval x Q=0) ∧
      ∀ x,eval x Q=0 → x∉T → ∃ H∈W,x∈H := by
  classical
  let W := {H : Submodule k (Vec k n) | finrank k H+1=n ∧ T≤H ∧ ∀ x∈H,eval x Q=0}
  have count : CardBound W 2 := by
    have le : 2≤n := by omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨finite,num⟩ := containedHyperplanes_count hom nz (by decide)
    have sub : W⊆{H : Submodule k (Vec k (d+2)) | finrank k H=d+1 ∧ ∀ x∈H,eval x Q=0} :=
      fun _ h ↦ ⟨by have := h.1;omega,h.2.2⟩
    exact ⟨finite.subset sub,by exact_mod_cast (Set.ncard_le_ncard sub finite).trans num⟩
  refine ⟨W,count,fun _ h ↦ h,?_⟩
  intro x root off
  let H := T⊔k ∙ x
  refine ⟨H,⟨by change finrank k (T⊔k ∙ x : Submodule k _)+1=n;rw [Submodule.finrank_sup_span_singleton off];omega,
    le_sup_left,?_⟩,(show k ∙ x≤H from le_sup_right) (Submodule.mem_span_singleton_self x)⟩
  intro y hy
  obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [add_comm,((quadric_translate_iff Q hom t).mpr (rad t ht)),hom.eval_smul,root,mul_zero]

private theorem binaryRadical_flagImage (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n)
    (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (T A U W : Submodule K (Vec K n)) (a : Vec K n) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → 2≤B → a≠0 → finrank K T+2=n → finrank K W+1=n →
      W⊓(dotProductEquiv K _ a).ker=T → A≤pencilTangentRadical F T → U≤A →
      coeffHeight F≤D*B^D → Height.mulHeight a≤D*B^D → planeHeight W≤D*B^D → planeHeight U≤D*B^D →
      CardBound (U.mkQ '' ((W:Set _) ∩ zeroBox F B)) (C*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨r,hr,residual⟩ := pencilRadical_factorImage latticeMinima divisibilityOnFlag K n hn D η one pos
  obtain ⟨s,hs,closed⟩ := smallRadical_linearTraceImage latticeMinima K n η pos
  obtain ⟨g,flag⟩ := divisibilityOnFlag K n 3 D η one pos
  let c := max r (s+g)
  refine ⟨c,hr.trans_le (le_max_left ..),?_⟩
  intro F T A U W a B geo cod big na td wd meet radical sub fh ah wh uh
  let H := (dotProductEquiv K _ a).ker
  have hd : finrank K H+1=n := by simpa [H] using
    (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  have ut : U≤T := fun u hu ↦ ((mem_pencilTangentRadical ..).mp (radical (sub hu))).1
  have boost {b : ℝ} (le : b≤c) : b*planeHeight U*B^((n:ℝ)-finrank K U-2+η)≤c*planeHeight U*B^((n:ℝ)-finrank K U-2+η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (Height.mulHeight_pos _).le)
      (Real.rpow_nonneg (by linarith) _)
  by_cases proper : ∃ p∈T,eval p F≠0
  · have inv (x : Vec K n) (hx : x∈T) (u : Vec K n) (hu : u∈U) : eval (x+u) F=eval x F := by
      obtain ⟨inside,kill⟩ := (mem_pencilTangentRadical ..).mp (radical (sub hu))
      have singular := (cubicHessian_self_zero_iff geo.1 u).mp (kill u inside)
      have vanish := (quadricHessian_spec (cubicPolar_homogeneous geo.1 u)).2.2 x
      change x ⬝ᵥ (quadricHessian K n (polar F u))*ᵥx=2*eval x (polar F u) at vanish
      rw [show quadricHessian K n (polar F u)=hessian F u from cubicHessianMap_apply geo.1 u,
        cubicHessian_mul_swap geo.1 u x,kill x hx,dotProduct_zero] at vanish
      have zero := (mul_eq_zero.mp vanish.symm).resolve_left (NeZero.ne (2:K))
      rw [cubic_add_polars geo.1,singular.1,zero,eval_polar_eq_dot_gradient,show gradientAt F u=0 from funext singular.2]
      simp [dot]
    have cross : ¬W≤H := by
      intro contained
      have eq : W=T := (inf_eq_left.mpr contained).symm.trans meet
      rw [eq] at wd
      omega
    have f := flag W H U F B big (meet ▸ ut) hd cross wh
      ((hyperplane_height_le_givenNormal H a na rfl).trans ah) uh geo.1 fh (meet ▸ proper)
      (fun x hx u hu ↦ inv x (meet ▸ hx) u hu)
    have rank : (finrank K W:ℝ)+1=n := by exact_mod_cast wd
    rw [show (finrank K W:ℝ)-finrank K U-1+η=(n:ℝ)-finrank K U-2+η by linarith] at f
    have both := ((closed U T B ut td.le big).union f).subset (S:=U.mkQ '' ((W:Set _)∩zeroBox F B)) (by
      rintro _ ⟨x,⟨inW,box⟩,rfl⟩
      by_cases hit : x∈H
      · exact Or.inl ⟨x,⟨meet ▸ ⟨inW,hit⟩,box.1⟩,rfl⟩
      · exact Or.inr ⟨x,⟨inW,hit,box⟩,rfl⟩)
    rw [←add_mul,←add_mul] at both
    exact both.weaken (boost (le_max_right ..))
  · push Not at proper
    exact (residual F T A U W a B geo.1 big na td wd meet radical sub proper
      (singularCodimThree_detectsTransversals geo cod T td proper) fh ah wh uh).weaken (boost (le_max_left ..))

private theorem binaryRadical_transverseNormal {K : Type} [Field K] [NumberField K] {n : ℕ}
    (a b : Vec K n) (M : ℝ) (ah : Height.mulHeight a≤M) (bh : Height.mulHeight b≤M)
    (T W : Submodule K (Vec K n)) (td : finrank K T+2=n) (wd : finrank K W+1=n) (sub : T≤W)
    (shape : (dotProductEquiv K _ a).ker⊓(dotProductEquiv K _ b).ker=T) :
    ∃ e : Vec K n,e≠0 ∧ Height.mulHeight e≤M ∧ W⊓(dotProductEquiv K _ e).ker=T := by
  let H (e : Vec K n) := (dotProductEquiv K _ e).ker
  have choose (e : Vec K n) (inside : T≤H e) (outside : ¬W≤H e) (small : Height.mulHeight e≤M) :
      ∃ v : Vec K n,v≠0 ∧ Height.mulHeight v≤M ∧ W⊓(dotProductEquiv K _ v).ker=T := by
    have nz : e≠0 := fun z ↦ outside (by simp [H,z])
    have strict : W⊓H e<W := lt_of_le_of_ne inf_le_left (fun eq ↦ outside (eq ▸ (inf_le_right : W⊓H e≤H e)))
    have dim := Submodule.finrank_lt_finrank_of_lt strict
    exact ⟨e,nz,small,(Submodule.eq_of_le_of_finrank_le (le_inf sub inside) (by omega)).symm⟩
  by_cases wa : W≤H a
  · have wb : ¬W≤H b := fun inc ↦ by
      have le := Submodule.finrank_mono (show W≤T from shape ▸ le_inf wa inc)
      omega
    exact choose b (shape ▸ inf_le_right) wb bh
  · exact choose a (shape ▸ inf_le_left) wa ah

/-- Every nonvertex difference in a binary system has a uniformly bounded polar
image in the quotient by the actual short span, including repeated factors.
No height of the singular difference space itself occurs in the estimate. -/
theorem binaryRadical_actualPolarImage (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n)
    (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (T A : Submodule K (Vec K n)) (a b h : Vec K n) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤D*B^D →
      (dotProductEquiv K _ a).ker⊓(dotProductEquiv K _ b).ker=T → finrank K T+2=n →
      Height.mulHeight a≤D*B^D → Height.mulHeight b≤D*B^D →
      A≤pencilTangentRadical F T → h∈A → h∉vertex F →
      let R := (2:ℝ)^finrank ℚ K
      h∈integralBox K n (R*B) →
      let U := integralBoxSpan A (R*B)
      CardBound (U.mkQ '' {x∈zeroBox F B | eval x (polar F h)=0})
        (C*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  classical
  obtain ⟨d,hd,spanHeight⟩ := integralBoxSpan_height_le_pow latticeMinima K n
  obtain ⟨q,hq,polarHeight⟩ := polarHyperplane_height K n hn
  let R := (2:ℝ)^finrank ℚ K
  let M := max (max (D+1) (n:ℝ)) (max (d*R^n) (q*D*R))
  have dM : D+1≤M := (le_max_left ..).trans (le_max_left ..)
  have nM : (n:ℝ)≤M := (le_max_right ..).trans (le_max_left ..)
  have uM : d*R^n≤M := (le_max_left ..).trans (le_max_right ..)
  have qM : q*D*R≤M := (le_max_right ..).trans (le_max_right ..)
  have mOne : 1≤M := by linarith
  obtain ⟨c,hc,flag⟩ := binaryRadical_flagImage K n hn M η mOne pos
  obtain ⟨l,hl,linear⟩ := smallRadical_linearTraceImage latticeMinima K n η pos
  refine ⟨l+2*c,by positivity,?_⟩
  intro F T A a b h B geo cod big fh joint td ah bh radical hh nv _ short U
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  have scale := one_le_mul_of_one_le_of_one_le ro bo
  have promote {k z : ℝ} (le : k≤M) (le' : z≤M) : k*B^z≤M*B^M :=
    mul_le_mul le (Real.rpow_le_rpow_of_exponent_le bo le') (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
  have price : D*B^D≤M*B^M := promote (by linarith) (by linarith)
  have hu : planeHeight U≤M*B^M := calc
    _ ≤ d*(R*B)^n := spanHeight A _ scale
    _ = (d*R^n)*B^(n:ℝ) := by rw [mul_pow,Real.rpow_natCast,mul_assoc]
    _ ≤ _ := promote uM nM
  have ker (t : Vec K n) (ht : t∈T) : quadricHessian K n (polar F h)*ᵥt=0 := by
    rw [show quadricHessian K n (polar F h)=hessian F h from cubicHessianMap_apply geo.1 h,
      cubicHessian_mul_swap geo.1 h t]
    exact ((mem_pencilTangentRadical ..).mp (radical hh)).2 t ht
  obtain ⟨W,num,member,cover⟩ := binaryRadical_cover (cubicPolar_homogeneous geo.1 h) nv T td ker
  let X := {x∈zeroBox F B | eval x (polar F h)=0}
  let N := c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)
  have openPart : CardBound (U.mkQ '' {x∈X | x∉T}) (2*N) := by
    apply cardBound_of_set_cover num _ (fun w ↦ U.mkQ '' ((w.val : Set _)∩zeroBox F B))
    · rintro _ ⟨x,⟨⟨box,zero⟩,out⟩,rfl⟩
      obtain ⟨w,hw,hit⟩ := cover x zero out
      exact ⟨⟨w,hw⟩,x,⟨hit,box⟩,rfl⟩
    · exact mul_nonneg (mul_nonneg hc.le (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)
    · intro w
      obtain ⟨wd,tw,van⟩ := member w w.property
      obtain ⟨e,ne,he,meet⟩ := binaryRadical_transverseNormal a b _ ah bh T w.val td wd tw joint
      have wh : planeHeight w.val≤M*B^M := calc
        _ ≤ q*coeffHeight F*(R*B) := polarHeight F w h _ geo.1 wd van nv scale short
        _ ≤ q*(D*B^D)*(R*B) := by gcongr
        _ = (q*D*R)*B^(D+1) := by rw [Real.rpow_add_one bp.ne'];ring
        _ ≤ _ := promote qM dM
      exact flag F T A U w e B geo cod big ne td wd meet radical (integralBoxSpan_le ..) (fh.trans price) (he.trans price) wh hu
  have ut : U≤T := fun x hx ↦ ((mem_pencilTangentRadical ..).mp (radical ((integralBoxSpan_le A (R*B)) hx))).1
  have all := ((linear U T B ut td.le big).union openPart).subset (S:=U.mkQ '' X) (by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hit : x∈T
    · exact Or.inl ⟨x,⟨hit,hx.1.1⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,hit⟩,rfl⟩)
  exact all.weaken (le_of_eq (by dsimp only [N];ring))

end DimensionGrowth
