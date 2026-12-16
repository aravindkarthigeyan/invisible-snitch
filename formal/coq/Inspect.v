(** Display the statement before printing the foundational assumptions.
    Print Assumptions alone does not show hypotheses before an arrow. *)
From Coq Require Import Reals.
Open Scope R_scope.
From Snitch Require Main Model Bridge Curved Speed Uniqueness Sweep
  Transform Shear Iteration Quotient Geometry Flow Glue Nonlinear.

Print Model.WinsWithin.
Print Model.FirstHit.
Print Model.Outward.
Print Main.SmoothCurves.
Print Main.GeometryStep.
Print Main.AnalysisStep.
Check Main.smooth_curves_of_two_lemmas.
Print Assumptions Main.smooth_curves_of_two_lemmas.
Check Main.nonlinear_example_for_every_speed.
Print Assumptions Main.nonlinear_example_for_every_speed.
Check Curved.example_half.
Print Assumptions Curved.example_half.
Check Main.witness_forces_contact.
Print Assumptions Main.witness_forces_contact.
Check Speed.unit_segment_sharp.
Print Assumptions Speed.unit_segment_sharp.
Check Speed.impossible_fast_target.
Print Assumptions Speed.impossible_fast_target.
Check Uniqueness.unique_hit_time.
Print Assumptions Uniqueness.unique_hit_time.
Check Geometry.straight_invariants.
Print Assumptions Geometry.straight_invariants.
Check Shear.turn_I2_zero.
Print Assumptions Shear.turn_I2_zero.
Check Shear.finite_polynomial_shears.
Print Assumptions Shear.finite_polynomial_shears.
Check Quotient.quotient_C2.
Print Assumptions Quotient.quotient_C2.
Check Iteration.picard_transport_limit.
Print Assumptions Iteration.picard_transport_limit.
Check Flow.flow_exists.
Print Assumptions Flow.flow_exists.
Check Transform.recover_graph_equation.
Print Assumptions Transform.recover_graph_equation.
Check Bridge.from_transport.
Print Assumptions Bridge.from_transport.
Check Bridge.tilted_graph_half_speed.
Print Assumptions Bridge.tilted_graph_half_speed.
Check Sweep.exact_graph_sweep.
Print Assumptions Sweep.exact_graph_sweep.
Check Glue.splice.
Print Assumptions Glue.splice.

(** The new results. Display the precise hypotheses along with each
    proof's foundational dependencies. *)
From Snitch Require AnalysisBase Average Initial InitialLip Mixed
  Coefficients Evolution Fixed SmallPDE Stack Analysis Consequences
  Boundary FastSweep Sharper.
Print Main.SmallGraph.
Print Main.Small.
Print InitialLip.SmallLipGraph.
Print InitialLip.SmallLip.
Print AnalysisBase.Reg.
Print AnalysisBase.JC.
Print AnalysisBase.GX.
Print AnalysisBase.GT.
Print AnalysisBase.Close.
Print SmallPDE.Estimates.
Print Analysis.TransformData.
Print Consequences.ExactBy.
Print Model.Admissible.
Print Model.Graph.
Print Curved.normalized.
Print Glue.Stage.
Check Average.avg_reg.
Print Assumptions Average.avg_reg.
Check Mixed.mixed_zero.
Print Assumptions Mixed.mixed_zero.
Check Initial.initial_transform.
Print Assumptions Initial.initial_transform.
Check InitialLip.initial_transform_lip.
Print Assumptions InitialLip.initial_transform_lip.
Check Coefficients.coefficient_bounds.
Print Assumptions Coefficients.coefficient_bounds.
Check Stack.stack_bounds.
Print Assumptions Stack.stack_bounds.
Check Evolution.frozen_exists.
Print Assumptions Evolution.frozen_exists.
Check Evolution.frozen_stable.
Print Assumptions Evolution.frozen_stable.
Check Fixed.field_fixed_point.
Print Assumptions Fixed.field_fixed_point.
Check SmallPDE.pde_solution.
Print Assumptions SmallPDE.pde_solution.
Check SmallPDE.pde_unique.
Print Assumptions SmallPDE.pde_unique.
Check Stack.stack_recovery.
Print Assumptions Stack.stack_recovery.
Check Analysis.transformed_data_control.
Print Assumptions Analysis.transformed_data_control.
Check Analysis.analysis_step.
Print Assumptions Analysis.analysis_step.
Check Consequences.small_graph_sweep.
Print Assumptions Consequences.small_graph_sweep.
Check Consequences.every_speed_small_graph.
Print Assumptions Consequences.every_speed_small_graph.
Check Consequences.every_speed_exact.
Print Assumptions Consequences.every_speed_exact.
Check FastSweep.fast_graph_sweep_sharp.
Print Assumptions FastSweep.fast_graph_sweep_sharp.
Check Sharper.graph_lower_bound.
Print Assumptions Sharper.graph_lower_bound.
Check Sharper.normalized_lower_bound.
Print Assumptions Sharper.normalized_lower_bound.
Check Sharper.near_optimal_sweep.
Print Assumptions Sharper.near_optimal_sweep.
Check Sharper.sharp_limit.
Print Assumptions Sharper.sharp_limit.
Check Sharper.every_speed_lip.
Print Assumptions Sharper.every_speed_lip.
Check Sharper.capture_subset.
Print Assumptions Sharper.capture_subset.
Check Analysis.smooth_curves_of_geometry.
Print Assumptions Analysis.smooth_curves_of_geometry.
Check Boundary.geometry_of_smooth_curves.
Print Assumptions Boundary.geometry_of_smooth_curves.
Check Consequences.geometric_boundary.
Print Assumptions Consequences.geometric_boundary.

(** Physical run, cut, and a sufficient geometric criterion. *)
From Snitch Require GlobalInverse SignedChart StraightRun SimilarStage
  Prefix Waiting FirstCut CutLimits Earlier SmoothWait Flatten Maneuvers FiniteLabels.
Print StraightRun.struck.
Print StraightRun.survives.
Print StraightRun.afterRun.
Print FirstCut.CutLimit.
Print Maneuvers.advance.
Print Maneuvers.Lands.
Print Maneuvers.FiniteLanding.
Check GlobalInverse.Finv_lip.
Print Assumptions GlobalInverse.Finv_lip.
Check SignedChart.initial_chart.
Print Assumptions SignedChart.initial_chart.
Check Prefix.stage_compose.
Print Assumptions Prefix.stage_compose.
Check SimilarStage.stage_rotated_preimage.
Print Assumptions SimilarStage.stage_rotated_preimage.
Check StraightRun.straight_hit_iff.
Print Assumptions StraightRun.straight_hit_iff.
Check StraightRun.straight_endpoint_iff.
Print Assumptions StraightRun.straight_endpoint_iff.
Check StraightRun.straight_separation.
Print Assumptions StraightRun.straight_separation.
Check FirstCut.first_cut.
Print Assumptions FirstCut.first_cut.
Check FirstCut.half_speed_gap.
Print Assumptions FirstCut.half_speed_gap.
Check FirstCut.earlier_side_limit.
Print Assumptions FirstCut.earlier_side_limit.
Check SmoothWait.waiting_chart_smooth.
Print Assumptions SmoothWait.waiting_chart_smooth.
Check SmoothWait.waiting_chart_regular.
Print Assumptions SmoothWait.waiting_chart_regular.
Check Flatten.flatten_bearing.
Print Assumptions Flatten.flatten_bearing.
Check Maneuvers.finite_landing_capture.
Print Assumptions Maneuvers.finite_landing_capture.
Check Maneuvers.smooth_curves_of_finite_landing.
Print Assumptions Maneuvers.smooth_curves_of_finite_landing.
Check FiniteLabels.finite_capture_normalized.
Print Assumptions FiniteLabels.finite_capture_normalized.
Check FiniteLabels.finite_labels_deadline.
Print Assumptions FiniteLabels.finite_labels_deadline.
Check FiniteLabels.finite_set_capture.
Print Assumptions FiniteLabels.finite_set_capture.

From Snitch Require JetBounds DivideZero SegmentInverse GraphInverse StereoDef Stereo.
Check JetBounds.sm_comp.
Print Assumptions JetBounds.sm_comp.
Check DivideZero.divide_zero_bound.
Print Assumptions DivideZero.divide_zero_bound.
Check SegmentInverse.unit_inverse.
Print Assumptions SegmentInverse.unit_inverse.
Check GraphInverse.straighten.
Print Assumptions GraphInverse.straighten.
Check Stereo.stereo_run_iff.
Print Assumptions Stereo.stereo_run_iff.

From Snitch Require LandingRate LandingChart LandingBounds Landing ArcGraph RadialGlue Bearing RotateBearing PolarSmooth FarArcs.
Check LandingBounds.landing_bounds.
Print Assumptions LandingBounds.landing_bounds.
Check LandingChart.landing_chart.
Print Assumptions LandingChart.landing_chart.
Check Landing.narrow_landing.
Print Assumptions Landing.narrow_landing.
Check ArcGraph.arc_graph_full.
Print Assumptions ArcGraph.arc_graph_full.
Check RadialGlue.glue_radii.
Print Assumptions RadialGlue.glue_radii.
Check Bearing.bearing_estimates.
Print Assumptions Bearing.bearing_estimates.
Check RotateBearing.shifted_t_gap.
Print Assumptions RotateBearing.shifted_t_gap.
Check PolarSmooth.polar_smooth.
Print Assumptions PolarSmooth.polar_smooth.
Check FarArcs.far_projection.
Print Assumptions FarArcs.far_projection.

From Snitch Require FarLanding CriticalValues RayDef RaySlope RayFinite RayFamily RotateFamily LoopRay AlignRay LoopCut ArcStability GenericAxis Shorten ShearShorten.
Check FarLanding.narrow_exact_capture.
Print Assumptions FarLanding.narrow_exact_capture.
Check FarLanding.far_exact_capture.
Print Assumptions FarLanding.far_exact_capture.
Check FarLanding.far_landing.
Print Assumptions FarLanding.far_landing.
Check FarLanding.geometry_of_far_placement.
Print Assumptions FarLanding.geometry_of_far_placement.
Check FarLanding.smooth_curves_of_far_placement.
Print Assumptions FarLanding.smooth_curves_of_far_placement.
Check CriticalValues.regular_subinterval.
Print Assumptions CriticalValues.regular_subinterval.
Check RayFamily.generic_first_crossing.
Print Assumptions RayFamily.generic_first_crossing.
Check LoopRay.loop_ray_exists.
Print Assumptions LoopRay.loop_ray_exists.
Check LoopCut.first_loop_stage.
Print Assumptions LoopCut.first_loop_stage.
Check ArcStability.strict_arcs_open.
Print Assumptions ArcStability.strict_arcs_open.
Check Shorten.short_family.
Print Assumptions Shorten.short_family.
Check ShearShorten.shear_shorten_stable.
Print Assumptions ShearShorten.shear_shorten_stable.

From Snitch Require FrameDef FrameBounds MovingFrame CrossingInverse DivideInterior StopScale StopParam StopChart StopCompletion.
Check MovingFrame.frame_equivalence.
Print Assumptions MovingFrame.frame_equivalence.
Check MovingFrame.frame_controls_safe.
Print Assumptions MovingFrame.frame_controls_safe.
Check MovingFrame.frame_prepares.
Print Assumptions MovingFrame.frame_prepares.
Check FrameBounds.frame_value_bounds.
Print Assumptions FrameBounds.frame_value_bounds.
Check FrameBounds.frame_derivative_bounds.
Print Assumptions FrameBounds.frame_derivative_bounds.
Check CrossingInverse.crossing_inverse.
Print Assumptions CrossingInverse.crossing_inverse.
Check DivideInterior.divide_interior.
Print Assumptions DivideInterior.divide_interior.
Check StopScale.stop_scale.
Print Assumptions StopScale.stop_scale.
Check StopParam.stop_param.
Print Assumptions StopParam.stop_param.
Check StopChart.stop_chart.
Print Assumptions StopChart.stop_chart.
Check StopCompletion.smooth_stop.
Print Assumptions StopCompletion.smooth_stop.

From Snitch Require LocalArc CutArcs BackDef BackRoot BackChart BackWait BackParam BackCompletion.
Check LocalArc.local_arc.
Print Assumptions LocalArc.local_arc.
Check CutArcs.first_loop_arcs.
Print Assumptions CutArcs.first_loop_arcs.
Check BackRoot.backRoot_unique.
Print Assumptions BackRoot.backRoot_unique.
Check BackRoot.backRoot_smooth.
Print Assumptions BackRoot.backRoot_smooth.
Check BackChart.back_chart.
Print Assumptions BackChart.back_chart.
Check BackWait.back_wait_regular.
Print Assumptions BackWait.back_wait_regular.
Check BackParam.back_param.
Print Assumptions BackParam.back_param.
Check BackCompletion.smooth_earlier.
Print Assumptions BackCompletion.smooth_earlier.
Check BackCompletion.back_component.
Print Assumptions BackCompletion.back_component.

From Snitch Require BackOrdinary FrontRoot FrontChart OffAxis CompletedSeparation CompletedRun RegularMotion OrdinaryMotion LongRun RobustLanding Reduction.
Check BackOrdinary.back_ordinary.
Print Assumptions BackOrdinary.back_ordinary.
Check FrontRoot.frontRoot_smooth.
Print Assumptions FrontRoot.frontRoot_smooth.
Check FrontChart.front_smooth.
Print Assumptions FrontChart.front_smooth.
Check OffAxis.off_axis_smooth.
Print Assumptions OffAxis.off_axis_smooth.
Check CompletedSeparation.completed_separation.
Print Assumptions CompletedSeparation.completed_separation.
Check CompletedRun.complete_run.
Print Assumptions CompletedRun.complete_run.
Check RegularMotion.tangent_comparison.
Print Assumptions RegularMotion.tangent_comparison.
Check OrdinaryMotion.ordinary_immersion.
Print Assumptions OrdinaryMotion.ordinary_immersion.
Check OrdinaryMotion.ordinary_family.
Print Assumptions OrdinaryMotion.ordinary_family.
Check LongRun.generic_long_run.
Print Assumptions LongRun.generic_long_run.
Check RobustLanding.robust_exact_capture.
Print Assumptions RobustLanding.robust_exact_capture.
Check Reduction.geometry_reduction.
Print Assumptions Reduction.geometry_reduction.
Check Reduction.smooth_curves_reduction.
Print Assumptions Reduction.smooth_curves_reduction.

From Snitch Require Tracking.
Print CompletedRun.CompletedStage.
Print Tracking.Profiles.
Print Tracking.Tracks.
Print Tracking.TrackedMotion.
Check Tracking.tracked_preparation.
Print Assumptions Tracking.tracked_preparation.
Print Reduction.LoopSurgery.
Print Reduction.LongReshaping.

From Snitch Require Oscillation.
Check Oscillation.uniform_oscillations.
Print Assumptions Oscillation.uniform_oscillations.
Check Oscillation.large_second_derivative.
Print Assumptions Oscillation.large_second_derivative.

From Snitch Require PowerParameters.
Check PowerParameters.simultaneous_powers.
Print Assumptions PowerParameters.simultaneous_powers.
Check PowerParameters.power_interval.
Print Assumptions PowerParameters.power_interval.
Check PowerParameters.transverse_power.
Print Assumptions PowerParameters.transverse_power.

From Snitch Require Unwrap EndpointChart Intrinsic ArcParameters.
Check Unwrap.unwrap_loop.
Print Assumptions Unwrap.unwrap_loop.
Check EndpointChart.endpoint_chart.
Print Assumptions EndpointChart.endpoint_chart.
Check Intrinsic.intrinsic_transverse.
Print Assumptions Intrinsic.intrinsic_transverse.
Check Intrinsic.intrinsic_interior.
Print Assumptions Intrinsic.intrinsic_interior.
Check ArcParameters.arc_parameters.
Print Assumptions ArcParameters.arc_parameters.

From Snitch Require ArcParameters ArcTrace EarlierChart ArcCompletion SurgeryPieces SurgeryMotion ProfileList OrdinaryProfile ProfileArc SurgeryArc LoopCompression OpeningEnds LoopGlue LoopOpening Untouched.
Check EarlierChart.earlier_local.
Print Assumptions EarlierChart.earlier_local.
Check ArcCompletion.arc_complete.
Print Assumptions ArcCompletion.arc_complete.
Check SurgeryMotion.rotate_decomposition.
Print Assumptions SurgeryMotion.rotate_decomposition.
Check OrdinaryProfile.ordinary_profile.
Print Assumptions OrdinaryProfile.ordinary_profile.
Check ProfileArc.arc_profile.
Print Assumptions ProfileArc.arc_profile.
Check SurgeryArc.earlier_arc.
Print Assumptions SurgeryArc.earlier_arc.
Check SurgeryArc.embedded_profiles.
Print Assumptions SurgeryArc.embedded_profiles.
Check LoopOpening.open_loop.
Print Assumptions LoopOpening.open_loop.
Check Untouched.untouched_loop.
Print Assumptions Untouched.untouched_loop.

From Snitch Require Surgery WordMotion WordComposition LongBounds HamDecomp HamStep.
Check Surgery.loop_surgery.
Print Assumptions Surgery.loop_surgery.
Check Surgery.geometry_of_long_reshaping.
Print Assumptions Surgery.geometry_of_long_reshaping.
Check Surgery.smooth_curves_of_long_reshaping.
Print Assumptions Surgery.smooth_curves_of_long_reshaping.
Check WordComposition.words_realized.
Print Assumptions WordComposition.words_realized.
Check LongBounds.launch_bounds.
Print Assumptions LongBounds.launch_bounds.
Check LongBounds.launch_decay.
Print Assumptions LongBounds.launch_decay.
Check HamStep.polynomial_splitting.
Print Assumptions HamStep.polynomial_splitting.

From Snitch Require HamIteration HamJet HamJetNear HamStability HamTracking ShortenCurve ShortenJets ShortenIdeal FrameShift ProfileLaunch StretchData AxialStretch CriticalRun Reshape.
Check HamTracking.track_hamiltonian.
Print Assumptions HamTracking.track_hamiltonian.
Check ShortenIdeal.ideal_shortening.
Print Assumptions ShortenIdeal.ideal_shortening.
Check FrameShift.shift_realized.
Print Assumptions FrameShift.shift_realized.
Check ProfileLaunch.profile_launch_close.
Print Assumptions ProfileLaunch.profile_launch_close.
Check AxialStretch.physical_axial_stretch.
Print Assumptions AxialStretch.physical_axial_stretch.
Check CriticalRun.critical_survives.
Print Assumptions CriticalRun.critical_survives.
Check Reshape.physical_reshaping.
Print Assumptions Reshape.physical_reshaping.
Check Reshape.smooth_curves_of_motions.
Print Assumptions Reshape.smooth_curves_of_motions.

From Snitch Require DensityDef Bernstein Density TensorHamiltonian TensorBox TensorLift TensorDensity WideGraph TensorCutoff GraphIsolation ShortenExtension Shortening CriticalLimits CriticalBounds TurnData TurnFields TurnOutput TurnRegular StraightTurnProof TurnCancellation TurnLaw TurnLimits TurnScaled TurnMean TurnAssembly TurnStretch SwapBalancing SwapKicks.
Check Density.dbox_approx.
Print Assumptions Density.dbox_approx.
Check ShortenExtension.smooth_shorten_extension.
Print Assumptions ShortenExtension.smooth_shorten_extension.
Check TensorDensity.extension_polynomials.
Print Assumptions TensorDensity.extension_polynomials.
Check Shortening.finite_shortening.
Print Assumptions Shortening.finite_shortening.
Check CriticalBounds.critical_close.
Print Assumptions CriticalBounds.critical_close.
Check StraightTurnProof.straight_turn.
Print Assumptions StraightTurnProof.straight_turn.
Check TurnCancellation.straight_turn_cancellation.
Print Assumptions TurnCancellation.straight_turn_cancellation.
Check SwapBalancing.swap_balancing.
Print Assumptions SwapBalancing.swap_balancing.
Check SwapKicks.swap_kicks.
Print Assumptions SwapKicks.swap_kicks.

(** Public statement checks. Keep all geometric inputs explicit. *)
From Snitch Require Capture Threshold Circle.
Print Main.FamilyOfCurves.
Print Main.Component.
Print Main.RegularParam.
Print Main.IsArc.
Print Main.IsLoop.
Print Model.Admissible.
Print Consequences.ExactBy.
Check (Capture.smooth_curves :
  forall (C:Model.Family) (v:R), Main.FamilyOfCurves C -> 0<v<1 ->
    exists T H, Model.Admissible H T /\ forall z, C z ->
      exists S b, b<=T /\ Model.FirstHit v H S z b).
Check (Circle.circle_exact_capture :
  forall d v:R, 0<d -> 0<v<1 ->
    exists T, Consequences.ExactBy v (fun z=>Model.sqdist z Model.origin=d^2) T).

From Snitch Require TurnJacobian TurnEstimate Capture Circle Threshold.
Check TurnEstimate.turn_approx.
Print Assumptions TurnEstimate.turn_approx.
Check Capture.long_reshaping.
Print Assumptions Capture.long_reshaping.
Check Capture.geometry_step.
Print Assumptions Capture.geometry_step.
Check Capture.smooth_curves.
Print Assumptions Capture.smooth_curves.
Check Capture.exact_capture.
Print Assumptions Capture.exact_capture.
Check Circle.circle_exact_capture.
Print Assumptions Circle.circle_exact_capture.
Check Circle.concentric_exact_capture.
Print Assumptions Circle.concentric_exact_capture.
Check Threshold.sharp_threshold.
Print Assumptions Threshold.sharp_threshold.
