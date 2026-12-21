// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_ready_valid_attachments_test.dart
// Proves the directional ready/valid attachment mappings.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 5))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

class _ReadyValidAttachmentHarness extends Module {
  _ReadyValidAttachmentHarness(int width)
      : super(
          name: 'ready_valid_attachment_harness',
          definitionName: 'ReadyValidAttachmentHarness',
        ) {
    final upstreamData =
        addInput('upstream_data', Logic(width: width), width: width);
    final upstreamValid = addInput('upstream_valid', Logic());
    final canAccept = addInput('can_accept', Logic());
    final downstreamReady = addInput('downstream_ready', Logic());
    final offerValid = addInput('offer_valid', Logic());
    final offeredPayload =
        addInput('offered_payload', Logic(width: width), width: width);

    final upstream = ReadyValidInterface(Logic(name: 'data', width: width));
    upstream.data <= upstreamData;
    upstream.valid <= upstreamValid;
    final acceptedPayload = Logic(name: 'accepted_payload', width: width);
    final ingress = ReadyValidIngressAttachmentPolicy<Logic>(
            supportsSameCycleReplacement: true)
        .attach(
      upstream: upstream,
      canAccept: canAccept,
      accept: Logic(name: 'accept'),
      payload: acceptedPayload,
    );

    final downstream = ReadyValidInterface(Logic(name: 'data', width: width));
    downstream.ready <= downstreamReady;
    final egress = ReadyValidEgressAttachmentPolicy<Logic>().attach(
      downstream: downstream,
      offerValid: offerValid,
      payload: offeredPayload,
      transfer: Logic(name: 'transfer'),
    );

    addOutput('upstream_ready') <= upstream.ready;
    addOutput('accept') <= ingress.accept;
    addOutput('accepted_payload', width: width) <= ingress.payload;
    addOutput('downstream_valid') <= downstream.valid;
    addOutput('transfer') <= egress.transfer;
    addOutput('downstream_data', width: width) <= downstream.data;
  }
}

Future<LeanModel> _model(int width) async {
  final harness = _ReadyValidAttachmentHarness(width);
  await harness.build();
  return LeanModel(
    harness,
    synthesizer: LeanSynthesizer(
      library: 'RohdHcl',
      genericWidths: true,
      plainLocals: true,
    ),
    name: 'ReadyValidAttachmentHarness_AnyWidth',
  );
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  test('directional mappings hold for every payload width', () async {
    final hashes = <String>{};
    for (final width in [1, 8, 64]) {
      hashes.add((await _model(width)).topDefinition.contentHash);
    }
    expect(hashes, hasLength(1));

    final model = await _model(8);
    expect(model.topDefinition.widthParameters, hasLength(4));
    expect(
      model.topDefinition.source,
      contains('(upstream_data : BitVec w_upstream_data) '
          '(upstream_valid : BitVec w_upstream_valid) '
          '(can_accept : BitVec w_upstream_valid) '
          '(downstream_ready : BitVec w_downstream_ready) '
          '(offer_valid : BitVec w_downstream_ready) '
          '(offered_payload : BitVec w_offered_payload)'),
    );
    final t = model.topName;
    final checks = LeanChecks()
      ..add(model, '''
theorem ${t}_ingress {wData wValid wReady wOffer : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec wValid)
    (downstream_ready offer_valid : BitVec wReady)
    (offered_payload : BitVec wOffer) :
    let result := $t upstream_data upstream_valid can_accept
      downstream_ready offer_valid offered_payload
    result.upstream_ready = can_accept ∧
      result.accept = upstream_valid &&& can_accept ∧
      result.accepted_payload = upstream_data := by
  constructor
  · rfl
  constructor <;> rfl

def ${t}_ingressLink {wData : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec 1)
    (downstream_ready offer_valid : BitVec 1)
    (offered_payload : BitVec wData) : ReadyValidLink (BitVec wData) :=
  let result := $t upstream_data upstream_valid can_accept
    downstream_ready offer_valid offered_payload
  { source := ⟨upstream_valid, result.upstream_ready, upstream_data⟩
    sink := ⟨upstream_valid, can_accept, result.accepted_payload⟩
    validConnected := rfl
    readyConnected := rfl
    payloadConnected := rfl }

def ${t}_ingressBoundaryLink {wData : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec 1) :
    ReadyValidLink (BitVec wData) :=
  ${t}_ingressLink upstream_data upstream_valid can_accept
    0#1 0#1 0#wData

theorem ${t}_ingressAction {wData : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec 1)
    (downstream_ready offer_valid : BitVec 1)
    (offered_payload : BitVec wData) :
    let result := $t upstream_data upstream_valid can_accept
      downstream_ready offer_valid offered_payload
    let link := ${t}_ingressLink upstream_data upstream_valid can_accept
      downstream_ready offer_valid offered_payload
    link.source.transfers = transferred result.accept upstream_data ∧
      link.sink.transfers = transferred result.accept upstream_data := by
  constructor <;> rfl

theorem ${t}_ingressPreservesStall {wData : Nat}
    (currentData nextData : BitVec wData)
    (currentValid currentReady nextValid nextReady : BitVec 1)
    (stable : ReadyValidSample.stableAfterStall
      ((${t}_ingressBoundaryLink currentData currentValid currentReady).source)
      ((${t}_ingressBoundaryLink nextData nextValid nextReady).source)) :
    ReadyValidSample.stableAfterStall
      ((${t}_ingressBoundaryLink currentData currentValid currentReady).sink)
      ((${t}_ingressBoundaryLink nextData nextValid nextReady).sink) :=
  ReadyValidLink.preservesStalledOffer _ _ stable

theorem ${t}_egress {wData wValid wReady wOffer : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec wValid)
    (downstream_ready offer_valid : BitVec wReady)
    (offered_payload : BitVec wOffer) :
    let result := $t upstream_data upstream_valid can_accept
      downstream_ready offer_valid offered_payload
    result.downstream_valid = offer_valid ∧
      result.transfer = offer_valid &&& downstream_ready ∧
      result.downstream_data = offered_payload := by
  constructor
  · rfl
  constructor <;> rfl

def ${t}_egressLink {wData : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec 1)
    (downstream_ready offer_valid : BitVec 1)
    (offered_payload : BitVec wData) : ReadyValidLink (BitVec wData) :=
  let result := $t upstream_data upstream_valid can_accept
    downstream_ready offer_valid offered_payload
  { source := ⟨offer_valid, downstream_ready, offered_payload⟩
    sink := ⟨result.downstream_valid, downstream_ready, result.downstream_data⟩
    validConnected := rfl
    readyConnected := rfl
    payloadConnected := rfl }

def ${t}_egressBoundaryLink {wData : Nat}
    (offer_valid downstream_ready : BitVec 1) (offered_payload : BitVec wData) :
    ReadyValidLink (BitVec wData) :=
  ${t}_egressLink 0#wData 0#1 0#1 downstream_ready offer_valid offered_payload

theorem ${t}_egressAction {wData : Nat}
    (upstream_data : BitVec wData) (upstream_valid can_accept : BitVec 1)
    (downstream_ready offer_valid : BitVec 1)
    (offered_payload : BitVec wData) :
    let result := $t upstream_data upstream_valid can_accept
      downstream_ready offer_valid offered_payload
    let link := ${t}_egressLink upstream_data upstream_valid can_accept
      downstream_ready offer_valid offered_payload
    link.source.transfers = transferred result.transfer offered_payload ∧
      link.sink.transfers = transferred result.transfer offered_payload := by
  constructor <;> rfl

theorem ${t}_egressPreservesStall {wData : Nat}
    (currentValid currentReady nextValid nextReady : BitVec 1)
    (currentPayload nextPayload : BitVec wData)
    (stable : ReadyValidSample.stableAfterStall
      ((${t}_egressBoundaryLink currentValid currentReady currentPayload).source)
      ((${t}_egressBoundaryLink nextValid nextReady nextPayload).source)) :
    ReadyValidSample.stableAfterStall
      ((${t}_egressBoundaryLink currentValid currentReady currentPayload).sink)
      ((${t}_egressBoundaryLink nextValid nextReady nextPayload).sink) :=
  ReadyValidLink.preservesStalledOffer _ _ stable

theorem ${t}_composedStream {wData : Nat}
    (upstream_data offered_payload : BitVec wData)
    (upstream_valid can_accept downstream_ready offer_valid : BitVec 1)
    (sameReady : can_accept = downstream_ready)
    (sameOffer : offer_valid = upstream_valid)
    (samePayload : offered_payload = upstream_data) :
    transferred
        ($t upstream_data upstream_valid can_accept
          downstream_ready offer_valid offered_payload).accept upstream_data =
      transferred
        ($t upstream_data upstream_valid can_accept
          downstream_ready offer_valid offered_payload).transfer offered_payload := by
  let result := $t upstream_data upstream_valid can_accept
    downstream_ready offer_valid offered_payload
  let link : ReadyValidLink (BitVec wData) :=
    { source := ⟨upstream_valid, can_accept, upstream_data⟩
      sink := ⟨offer_valid, downstream_ready, offered_payload⟩
      validConnected := sameOffer.symm
      readyConnected := sameReady
      payloadConnected := samePayload.symm }
  have transfers := link.transfers_eq
  change transferred result.accept upstream_data =
    transferred result.transfer offered_payload
  rw [show result.accept = upstream_valid &&& can_accept by rfl,
    show result.transfer = offer_valid &&& downstream_ready by rfl]
  exact transfers

theorem ${t}_traceTransfers {wData : Nat}
    (links : List (ReadyValidLink (BitVec wData))) :
    ReadyValidLink.sourceTrace links = ReadyValidLink.sinkTrace links :=
  ReadyValidLink.traceTransfers_eq links

theorem ${t}_cascadeAcrossLinks {wData : Nat}
    (links : List (ReadyValidLink (BitVec wData)))
    (sourceAccepted sinkDelivered upstreamRetained downstreamRetained :
      List (BitVec wData))
    (upstream : ReadyValidLink.sourceTrace links ++ upstreamRetained =
      sourceAccepted)
    (downstream : sinkDelivered ++ downstreamRetained =
      ReadyValidLink.sinkTrace links) :
    sinkDelivered ++ downstreamRetained ++ upstreamRetained = sourceAccepted :=
  StreamContract.cascadeAcrossLinks links upstream downstream

${model.kernelCheckedAudit('${t}_ingress')}
${model.kernelCheckedAudit('${t}_egress')}
${model.kernelCheckedAudit('${t}_ingressAction')}
${model.kernelCheckedAudit('${t}_egressAction')}
${model.kernelCheckedAudit('${t}_ingressPreservesStall')}
${model.kernelCheckedAudit('${t}_egressPreservesStall')}
${model.kernelCheckedAudit('${t}_composedStream')}
${model.kernelCheckedAudit('${t}_traceTransfers')}
${model.kernelCheckedAudit('${t}_cascadeAcrossLinks')}
''',
          imports: const ['RohdHcl.Spec.ReadyValid'],
          opens: const ['RohdHcl.Gen', 'RohdHcl.Spec']);
    await checks.run();
  });
}
