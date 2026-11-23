#import <AppKit/AppKit.h>

// Test-only document receiver. A separate receipt records what the launched
// application actually read, independently of the Host's HTTP acknowledgement.
@interface Receiver : NSObject <NSApplicationDelegate>
@end
@implementation Receiver
- (void)application:(NSApplication *)app openFiles:(NSArray<NSString *> *)paths {
    NSURL *directory = NSBundle.mainBundle.bundleURL.URLByDeletingLastPathComponent;
    NSString *extension = [NSBundle.mainBundle objectForInfoDictionaryKey:@"FixtureExtension"];
    NSURL *expected = [directory URLByAppendingPathComponent:[@"delivery" stringByAppendingPathExtension:extension]];
    NSString *file = paths.count == 1 ? paths.firstObject.stringByResolvingSymlinksInPath : nil;
    NSURL *other = [directory URLByAppendingPathComponent:[@"other" stringByAppendingPathExtension:extension]];
    BOOL primary = [file isEqual:expected.path.stringByResolvingSymlinksInPath];
    if (primary || [file isEqual:other.path.stringByResolvingSymlinksInPath]) {
        NSData *data = [NSData dataWithContentsOfFile:file];
        NSDictionary *receipt = @{@"pid": @(NSProcessInfo.processInfo.processIdentifier),
                                  @"path": file, @"data": [data base64EncodedStringWithOptions:0]};
        NSData *json = [NSJSONSerialization dataWithJSONObject:receipt options:0 error:NULL];
        [json writeToURL:[directory URLByAppendingPathComponent:(primary ? @"receipt" : @"other-receipt")] atomically:YES];
    }
    [app replyToOpenOrPrint:NSApplicationDelegateReplySuccess];
    [app terminate:nil];
}
@end
int main(void) {
    @autoreleasepool {
        NSApplication *app = [NSApplication sharedApplication];
        Receiver *delegate = [Receiver new];
        app.delegate = delegate;
        [app setActivationPolicy:NSApplicationActivationPolicyAccessory];
        [NSTimer scheduledTimerWithTimeInterval:10 repeats:NO block:^(NSTimer *timer) { [app terminate:nil]; }];
        [app run];
    }
    return 0;
}
